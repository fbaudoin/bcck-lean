module

public import BCCK.WhiteHeatChainRecursion
public import BCCK.WhiteHeatChainMeasure
public import BCCK.TimeWeightedWhiteHeatEnergy
public import BCCK.HeatInitialProfile

/-! # Genuine original product-L² energy of the literal ordered white heat chain

The earlier coordinates form their actual sigma-finite product measure.
Induction applies the proved white heat-row estimate and its Gamma/Laplace
majorant, with the original positive-time initial bound and no probability
normalization of the earlier-coordinate measure.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.WhiteHeatChainEnergy
open WhiteHeatChainRecursion
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)
local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- The actual deterministic earlier-chain field, with all terminal variables retained. -/
def earlier (k : ℕ) (q : (ℝ × (Fin k → ℝ × X)) × X) : ℝ :=
  chain p initial β k q.1.2 q.1.1 q.2

/-- The exact scalar source heat weighting, before the outside beta factor. -/
def weighted (k : ℕ) (T : ℝ) (x : X) : ((ℝ × (Fin k → ℝ × X)) × X) → ℝ :=
  RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) (earlier p initial β k)

/-- The actual last-coordinate chain agrees literally with the actual heat-energy integrand. -/
theorem chain_reshape (k : ℕ) (w : Fin (k + 1) → ℝ × X) (T : ℝ) (x : X) :
    chain p initial β (k + 1) w T x = β * weighted p initial β k T x
      (WhiteHeatChainMeasure.reshape k w) := by
  classical
  rw [WhiteHeatChainMeasure.reshape_apply]
  by_cases hs : 0 < (w (Fin.last k)).1 ∧ (w (Fin.last k)).1 < T
  · simp only [chain, ite_eq_left hs, weighted, RandomCovarianceEnergy.temporalWeighted,
      AdditiveHeatConvolution.kernel, mem_Ioo, earlier]
    ring
  · simp only [chain, ite_eq_right hs, weighted, RandomCovarianceEnergy.temporalWeighted,
      AdditiveHeatConvolution.kernel, mem_Ioo, earlier]
    ring

variable (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hi : Measurable (Function.uncurry initial))
include hp hi

/-- Joint original earlier-coordinate measurability, including the terminal time and point. -/
theorem measurable_earlier (k : ℕ) : Measurable (earlier p initial β k) :=
  (measurable_chain p initial β hp hi k).comp
    (show Measurable (fun q : (ℝ × (Fin k → ℝ × X)) × X ↦ ((q.1.1, q.2), q.1.2)) by fun_prop)

/-- The literal weighted heat-chain field is jointly measurable. -/
theorem measurable_weighted (k : ℕ) (T : ℝ) (x : X) : Measurable (weighted p initial β k T x) :=
  RandomCovarianceEnergy.measurable_temporalWeighted
    (AdditiveHeatConvolution.measurable_kernel p hp T x) (measurable_earlier p initial β hp hi k)

/-- Exact original nonnegative energy transport through the last-slot measure equivalence. -/
theorem energy_reshape (k : ℕ) (T : ℝ) (x : X) :
    (∫⁻ w, ENNReal.ofReal (chain p initial β (k + 1) w T x ^ 2) ∂P (k + 1)) =
      ENNReal.ofReal (β ^ 2) * ∫⁻ q, ENNReal.ofReal (weighted p initial β k T x q ^ 2)
        ∂(TemporalNoise.timeMeasure.prod (P k)).prod μ := by
  simp_rw [chain_reshape p initial β, mul_pow, ENNReal.ofReal_mul (sq_nonneg β)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact WhiteHeatChainMeasure.lintegral_reshape μ k _
    ((measurable_weighted p initial β hp hi k T x).pow_const 2).ennreal_ofReal

omit hp hi

/-- The exact finite scalar Gamma/Laplace factor of one original white heat step. -/
def lagConstant (r C ρ : ℝ) : ℝ :=
  (C * 2 ^ (-r)) * ((1 / ρ) ^ (-r + 1) * Real.Gamma (-r + 1))

/-- Nonnegativity follows from the genuine white admissible exponent and positive damping. -/
theorem lagConstant_nonneg (r C ρ : ℝ) (hr : r < 1) (hC : 0 ≤ C) (hρ : 0 < ρ) :
    0 ≤ lagConstant r C ρ := by
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.Gamma_pos_of_pos (by linarith)).le)

variable (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
include hp hi hsym hCK hu

/-- Actual all-order original squared energy, obtained by literal heat-chain induction. -/
theorem energy_le (hr : r < 1) (hC : 0 ≤ C) (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hinit : ∀ t > 0, ∀ x, initial t x ^ 2 ≤ B) (k : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    (∫⁻ w, ENNReal.ofReal (chain p initial β k w T x ^ 2) ∂P k) ≤
      ENNReal.ofReal (B * (β ^ 2 * lagConstant r C ρ) ^ k * Real.exp (ρ * T)) := by
  induction k generalizing T x with
  | zero =>
    simp only [chain, lintegral_const, measure_univ, mul_one, pow_zero, mul_one]
    exact ENNReal.ofReal_le_ofReal ((hinit T hT x).trans
      (le_mul_of_one_le_right hB (Real.one_le_exp (mul_nonneg hρ.le hT.le))))
  | succ k ih =>
    rw [energy_reshape μ p initial β hp hi]
    have hB' : 0 ≤ B * (β ^ 2 * lagConstant r C ρ) ^ k :=
      mul_nonneg hB (pow_nonneg (mul_nonneg (sq_nonneg β) (lagConstant_nonneg r C ρ hr hC hρ)) k)
    have he := TimeWeightedWhiteHeatEnergy.exponential_bound (P k) μ p hp hsym hCK r C hu
      hr hC T hT x (earlier p initial β k) (measurable_earlier p initial β hp hi k)
      ρ (B * (β ^ 2 * lagConstant r C ρ) ^ k) hρ hB'
      (fun s hs y ↦ ih s hs.1 y)
    refine (mul_le_mul' le_rfl he).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg β)]
    congr 1
    simp only [pow_succ, lagConstant]
    ring

/-- Genuine original product-L² membership follows, rather than being a tensor-membership premise. -/
theorem memLp_chain (hr : r < 1) (hC : 0 ≤ C) (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hinit : ∀ t > 0, ∀ x, initial t x ^ 2 ≤ B) (k : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    MemLp (fun w ↦ chain p initial β k w T x) 2 (P k) := by
  have hm : Measurable (fun w ↦ chain p initial β k w T x) :=
    (measurable_chain p initial β hp hi k).comp
      (show Measurable (fun w : Fin k → ℝ × X ↦ ((T, x), w)) by fun_prop)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  have he := (energy_le μ p initial β hp hi hsym hCK r C hu hr hC ρ B hρ hB hinit k T hT x).trans_lt
    ENNReal.ofReal_lt_top
  change (∫⁻ w, ‖chain p initial β k w T x ^ 2‖ₑ ∂P k) < ∞
  simpa only [Real.enorm_eq_ofReal_abs, abs_sq] using he

end BCCK.WhiteHeatChainEnergy
