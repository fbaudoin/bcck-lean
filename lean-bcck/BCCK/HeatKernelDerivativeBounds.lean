module

public import BCCK.HeatKernelTimeDerivative
public import BCCK.SourceHeatGeneratorIdentification

/-! # Exact all-point original heat time-derivative bounds

The derivative of the actual fixed-row pairing is controlled by the original
operator norm derivative and genuine heat-row norms. This yields the source
2/t diagonal bound, then its original structural time-power estimate.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatKernelDerivativeBounds
open HeatResolventComplexification HeatKernelTimeDerivative

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)


local notation "H" => Lp ℂ 2 μ
local notation "D" => HeatOperatorDerivative.derivative μ p hp hn hmass hsym r C hu hc hCK
local notation "row" => HeatRows.row μ p hp hsym hCK

/-- Genuine original heat-row norms and operator norm bound control the fixed derivative pairing. -/
theorem norm_pairingDerivative_le (a : ℝ) (ha : 0 < a) (x z : X) (u : ℝ) (hu' : 0 < u) :
    ‖pairingDerivative μ p hp hn hmass hsym r C hu hc hCK a ha x z u‖ ≤
      u⁻¹ * ‖row a ha x‖ * ‖row a ha z‖ := by
  change ‖(inner ℂ (ofReal μ (row a ha x)) (D u (ofReal μ (row a ha z)))).re‖ ≤ _
  calc
    _ ≤ ‖inner ℂ (ofReal μ (row a ha x)) (D u (ofReal μ (row a ha z)))‖ := by
      simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm
        (inner ℂ (ofReal μ (row a ha x)) (D u (ofReal μ (row a ha z))))
    _ ≤ ‖ofReal μ (row a ha x)‖ * ‖D u (ofReal μ (row a ha z))‖ := norm_inner_le_norm _ _
    _ ≤ ‖ofReal μ (row a ha x)‖ * (‖D u‖ * ‖ofReal μ (row a ha z)‖) :=
      mul_le_mul_of_nonneg_left ((D u).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖ofReal μ (row a ha x)‖ * (u⁻¹ * ‖ofReal μ (row a ha z)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (HeatOperatorDerivative.norm_derivative_le μ p hp hn hmass hsym r C hu hc hCK u hu')
          (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [OriginalInverseReal.norm_ofReal, OriginalInverseReal.norm_ofReal]; ring

include hp hn hmass hsym hu hc hCK in
/-- The actual all-point time derivative has exactly the source diagonal heat-kernel bound. -/
theorem derivative_diagonal_bound (t : ℝ) (ht : 0 < t) (x z : X) :
    |deriv (fun u : ℝ ↦ p u x z) t| ≤
      (2 / t) * Real.sqrt (p (t / 2) x x * p (t / 2) z z) := by
  have ha : 0 < t / 4 := div_pos ht (by norm_num)
  have hta : 2 * (t / 4) < t := by linarith
  rw [(hasDerivAt_kernel μ p hp hn hmass hsym r C hu hc hCK
    (t / 4) ha x z t hta).deriv]
  have hb := norm_pairingDerivative_le μ p hp hn hmass hsym r C hu hc hCK
    (t / 4) ha x z (t - 2 * (t / 4)) (sub_pos.mpr hta)
  have hrow (y : X) : ‖row (t / 4) ha y‖ = Real.sqrt (p (t / 2) y y) := by
    have he := HeatRows.norm_row_sq μ p hp hsym hCK (t / 4) ha y
    have htime : t / 4 + t / 4 = t / 2 := by ring
    rw [htime] at he
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  rw [show t - 2 * (t / 4) = t / 2 by ring, inv_div, hrow x, hrow z] at hb
  rw [show t - 2 * (t / 4) = t / 2 by ring, ← Real.norm_eq_abs]
  exact hb.trans_eq (by rw [mul_assoc, ← Real.sqrt_mul (hn (t / 2) (half_pos ht) x x)])

/-- An explicit positive derivative coefficient depends only on the original heat-bound data. -/
def coefficient (r C : ℝ) : ℝ := 2 * (max C 0 + 1) * 2 ^ r

/-- The structural time-derivative coefficient is strictly positive, with no sign premise on C. -/
theorem coefficient_pos (r C : ℝ) : 0 < coefficient r C :=
  mul_pos (mul_pos (by norm_num) (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _)

include hp hn hmass hsym hu hc hCK in
/-- The actual original time derivative obeys the exact structural source power t^(-1-r). -/
theorem derivative_power_bound (t : ℝ) (ht : 0 < t) (x z : X) :
    |deriv (fun u : ℝ ↦ p u x z) t| ≤ coefficient r C * t ^ (-1 - r) := by
  let B := (max C 0 + 1) * (t / 2) ^ (-r)
  have ht2 : 0 < t / 2 := half_pos ht
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.rpow_nonneg ht2.le _)
  have hx : p (t / 2) x x ≤ B := (hu (t / 2) ht2 x x).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0])
      (Real.rpow_nonneg ht2.le _))
  have hz : p (t / 2) z z ≤ B := (hu (t / 2) ht2 z z).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0])
      (Real.rpow_nonneg ht2.le _))
  have hprod : p (t / 2) x x * p (t / 2) z z ≤ B ^ 2 := by
    simpa only [pow_two] using mul_le_mul hx hz (hn (t / 2) ht2 z z) hB
  have hsqrt : Real.sqrt (p (t / 2) x x * p (t / 2) z z) ≤ B :=
    (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq hB)
  calc
    _ ≤ (2 / t) * Real.sqrt (p (t / 2) x x * p (t / 2) z z) :=
      derivative_diagonal_bound μ p hp hn hmass hsym r C hu hc hCK t ht x z
    _ ≤ (2 / t) * B := mul_le_mul_of_nonneg_left hsqrt (div_pos (by norm_num) ht).le
    _ = _ := by
      dsimp only [B, coefficient]
      rw [Real.div_rpow ht.le (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) r, div_inv_eq_mul,
        show -1 - r = (-1 : ℝ) + (-r) by ring, Real.rpow_add ht, Real.rpow_neg_one]
      ring

include hp hn hmass hsym hu hc hCK in
/-- The same positive structural constant works before all times and spatial points. -/
theorem uniform_derivative_bound : ∃ A : ℝ, 0 < A ∧ ∀ t > 0, ∀ x z,
    |deriv (fun u : ℝ ↦ p u x z) t| ≤ A * t ^ (-1 - r) :=
  ⟨coefficient r C, coefficient_pos r C,
    derivative_power_bound μ p hp hn hmass hsym r C hu hc hCK⟩

end BCCK.HeatKernelDerivativeBounds

namespace BCCK.SourceHeatKernelTimeDerivative

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "hc" => SourceHeatGeneratorIdentification.orbitContinuous μ p
  k.measurable k.nonneg k.mass k.symmetric r C hu s

include k hu s in
/-- Original source objects derive C¹, the exact diagonal derivative bound and uniform power. -/
theorem regularity :
    (∀ x z, ContDiffOn ℝ 1 (fun u : ℝ ↦ p u x z) (Ioi (0 : ℝ))) ∧
      (∀ t > 0, ∀ x z, |deriv (fun u : ℝ ↦ p u x z) t| ≤
        (2 / t) * Real.sqrt (p (t / 2) x x * p (t / 2) z z)) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ t > 0, ∀ x z,
        |deriv (fun u : ℝ ↦ p u x z) t| ≤ A * t ^ (-1 - r) :=
  ⟨HeatKernelTimeDerivative.contDiffOn_kernel μ p k.measurable k.nonneg k.mass k.symmetric
      r C hu hc k.chapman,
    HeatKernelDerivativeBounds.derivative_diagonal_bound μ p
      k.measurable k.nonneg k.mass k.symmetric r C hu hc k.chapman,
    HeatKernelDerivativeBounds.uniform_derivative_bound μ p
      k.measurable k.nonneg k.mass k.symmetric r C hu hc k.chapman⟩

end BCCK.SourceHeatKernelTimeDerivative
