module

public import BCCK.HeatRowGenerator
public import BCCK.HeatKernelDerivativeBounds

/-! # Second time derivatives from the first strong derivatives of both heat rows -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section

namespace BCCK.HeatKernelSecondDerivative
open HeatResolventComplexification HeatRowGenerator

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

local notation "row" => HeatRows.row μ p hp hsym hCK
local notation "D" => HeatRowGenerator.rowDerivative μ p hp hn hmass hsym r C hu hc hCK

set_option maxHeartbeats 800000 in
/-- The strong row derivative is bounded by the exact half-time row norm. -/
theorem norm_rowDerivative_le (t : ℝ) (ht : 0 < t) (x : X) :
    ‖D t ht x‖ ≤ (2/t) * Real.sqrt (p t x x) := by
  let f := row (t/2) (half_pos ht) x
  let A := HeatOperatorDerivative.derivative μ p hp hn hmass hsym r C hu hc hCK (t-t/2)
  have hnorm (g : Lp ℂ 2 μ) : ‖realPart μ g‖ ≤ ‖g‖ := by
    have he := norm_sq_split μ g
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [he]
    linarith only [sq_nonneg ‖imagPart μ g‖]
  have hhalf : t-t/2=t/2 := by ring
  have hA : ‖A‖ ≤ 2/t := by
    have h := HeatOperatorDerivative.norm_derivative_le μ p hp hn hmass hsym r C hu hc hCK
      (t-t/2) (by linarith)
    exact h.trans_eq (by rw [hhalf,inv_div])
  have hf : ‖f‖ = Real.sqrt (p t x x) := by
    have he := HeatRows.norm_row_sq μ p hp hsym hCK (t/2) (half_pos ht) x
    rw [add_halves] at he
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  change ‖realPart μ (A (ofReal μ f))‖ ≤ _
  calc
    _ ≤ ‖A (ofReal μ f)‖ := hnorm _
    _ ≤ ‖A‖ * ‖ofReal μ f‖ := A.le_opNorm _
    _ ≤ (2/t) * ‖ofReal μ f‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ = _ := by rw [OriginalInverseReal.norm_ofReal, hf]

/-- Differentiating the first-derivative pairing in the second time variable
gives the second derivative of the literal kernel. -/
theorem hasDerivAt_deriv_kernel (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : X) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ p s x y) t)
      (inner ℝ (D a ha x) (D b hb y)) (a+b) := by
  let L : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (D a ha x)
  have hd := L.hasFDerivAt.comp_hasDerivAt b
    (hasDerivAt_curve μ p hp hn hmass hsym r C hu hc hCK b hb y)
  have hshift := ((hasDerivAt_id (a+b)).sub_const a)
  have he : a+b-a=b := by ring
  have hd' := hd.comp_of_eq (a+b) hshift he.symm
  simp only [mul_one] at hd'
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show a < a+b by linarith)] with t ht
  have ht' : 0 < t-a := sub_pos.mpr ht
  change deriv (fun s : ℝ ↦ p s x y) t =
    inner ℝ (D a ha x) (curve μ p hp hsym hCK y (t-a))
  rw [curve_pos μ p hp hsym hCK y _ ht',
    inner_rowDerivative μ p hp hn hmass hsym r C hu hc hCK a (t-a) ha ht' x y,
    show a+(t-a)=t by ring]

include hp hn hmass hsym hu hc hCK in
set_option maxHeartbeats 800000 in
/-- The doubled row-derivative pairing has a uniform structural bound. -/
theorem second_derivative_power_bound (t : ℝ) (ht : 0 < t) (x y : X) :
    |deriv (fun a : ℝ ↦ deriv (fun s : ℝ ↦ p s x y) a) t| ≤
      (16 * (max C 0 + 1) * 2^r) * t^(-2-r) := by
  have ha := half_pos ht
  have hd := hasDerivAt_deriv_kernel μ p hp hn hmass hsym r C hu hc hCK
    (t/2) (t/2) ha ha x y
  rw [add_halves] at hd
  let B := (max C 0 + 1) * (t/2)^(-r)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdiag (z : X) : p (t/2) z z ≤ B :=
    (hu (t/2) ha z z).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left C 0]) (Real.rpow_nonneg ha.le _))
  have hbound (z : X) : ‖D (t/2) ha z‖ ≤ (4/t)*Real.sqrt B := by
    apply (norm_rowDerivative_le μ p hp hn hmass hsym r C hu hc hCK (t/2) ha z).trans
    rw [show (2:ℝ)/(t/2)=4/t by ring]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdiag z)) (by positivity)
  rw [hd.deriv, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖D (t/2) ha x‖ * ‖D (t/2) ha y‖ := norm_inner_le_norm _ _
    _ ≤ ((4/t)*Real.sqrt B)*((4/t)*Real.sqrt B) :=
      mul_le_mul (hbound x) (hbound y) (norm_nonneg _) (by positivity)
    _ = (4/t)^2 * B := by rw [← pow_two, mul_pow, Real.sq_sqrt hB]
    _ = _ := by
      dsimp only [B]
      rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) r,
        div_inv_eq_mul, show -2-r = (-2:ℝ)+(-r) by ring, Real.rpow_add ht,
        Real.rpow_neg ht.le (2:ℝ), Real.rpow_two]
      ring

end BCCK.HeatKernelSecondDerivative
