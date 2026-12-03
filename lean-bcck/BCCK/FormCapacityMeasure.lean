module
public import BCCK.FormCapacity
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
/-! # Original spatial measure is controlled by genuine shifted-form capacity

For a contractive actual form inclusion into spatial L², genuine variational
tests and the actual L² Markov inequality bound the original spatial measure
by the test cost. Taking actual open supersets yields measure ≤ capacity for
EVERY set. The original heat-energy norm identity derives the contractive
inclusion in the source wrapper, rather than supplying the target bound.
Thus capacity-zero sets are genuinely spatially null. No complete measure,
finite spatial volume, quasi-continuity or hitting characterization is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.FormCapacityMeasure
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hj : ∀ u, ‖j u‖ ≤ ‖u‖)

include hj in
omit [TopologicalSpace X] [BorelSpace X] in
/-- Every genuine test controls the original measure of its measurable test set. -/
theorem measure_le_testCapacity (A : Set X) (hA : MeasurableSet A) :
    μ A ≤ FormCapacity.testCapacity μ j A := by
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  have hglob := (ae_restrict_iff' hA).mp hu
  have hset : μ A ≤ μ {x | (1 : ℝ≥0∞) ≤ ‖(j u : X → ℝ) x‖ₑ} := by
    apply measure_mono_ae
    filter_upwards [hglob] with x hx hxA
    have he : (1 : ℝ) ≤ ‖(j u : X → ℝ) x‖ := (hx hxA).trans (le_abs_self _)
    change (1 : ℝ≥0∞) ≤ (‖(j u : X → ℝ) x‖₊ : ℝ≥0∞)
    exact_mod_cast he
  have hmarkov := Lp.meas_ge_le_mul_pow_enorm (j u)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (ε := 1) (by simp)
  have hm : μ {x | (1 : ℝ≥0∞) ≤ ‖(j u : X → ℝ) x‖ₑ} ≤ ENNReal.ofReal (‖j u‖^2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    simpa only [inv_one, ENNReal.one_rpow, one_mul, ENNReal.toReal_ofNat,
      ENNReal.rpow_two, one_pow] using hmarkov
  exact hset.trans (hm.trans (ENNReal.ofReal_le_ofReal
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hj u))))

include hj in
/-- The original spatial measure is bounded by actual outer variational capacity. -/
theorem measure_le_capacity (A : Set X) : μ A ≤ FormCapacity.capacity μ j A := by
  apply le_iInf
  intro U
  apply le_iInf
  intro hU
  apply le_iInf
  intro hAU
  exact (measure_mono hAU).trans (measure_le_testCapacity μ j hj U hU.measurableSet)

include hj in
/-- Capacity-zero sets are null for the SAME actual spatial measure. -/
theorem measure_zero_of_capacity_zero (A : Set X) (hA : FormCapacity.capacity μ j A = 0) :
    μ A = 0 := by
  apply le_antisymm _ zero_le
  exact (measure_le_capacity μ j hj A).trans_eq hA
end BCCK.FormCapacityMeasure

namespace BCCK.OriginalCapacityMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s

/-- The original spatial measure is bounded by actual outer variational capacity. -/
theorem measure_le_capacity (A : Set X) :
    μ A ≤ OriginalFormCapacity.capacity μ p hp hn hmass hsym r C hu s A := by
  apply FormCapacityMeasure.measure_le_capacity μ j _ A
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [OriginalHeatEnergy.norm_sq]
  exact le_add_of_nonneg_right (SemigroupClosedEnergy.energy_nonneg s.operator
    s.continuous con sym s.comp s.zero u)

/-- Capacity-zero sets are null for the SAME actual spatial measure. -/
theorem measure_zero_of_capacity_zero (A : Set X)
    (hA : OriginalFormCapacity.capacity μ p hp hn hmass hsym r C hu s A = 0) : μ A = 0 := by
  apply le_antisymm _ zero_le
  exact (measure_le_capacity μ p hp hn hmass hsym r C hu s A).trans_eq hA
end BCCK.OriginalCapacityMeasure
