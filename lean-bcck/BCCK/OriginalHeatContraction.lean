module
public import BCCK.SourceHeatKernelProperties
public import BCCK.HeatL2Semigroup
/-! # Contraction and symmetry of the GIVEN original heat semigroup

The original source operator is identified at each positive time with the
actual bounded heat-kernel L² operator by its real kernel representation.
Contraction and symmetry therefore belong to the SAME original family; its
zero edge is its given identity. No original bounded generator, target operator
norm or Hilbert symmetry assertion is assumed.
-/

@[expose] public section
open MeasureTheory
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalHeatContraction
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

include hp in
/-- Joint positive-time continuity gives genuine measurability of each original slice. -/
theorem measurable_slice (t : ℝ≥0) (ht : 0 < t) :
    Measurable (Function.uncurry (p t)) := by
  simpa only [PositiveTimeHeat.zeroExtend_of_pos p (show 0 < (t:ℝ) from ht),
    Function.uncurry_def] using
    (PositiveTimeHeat.continuous_slice p hp t (show 0 < (t:ℝ) from ht)).measurable

/-- The actual given operator equals the constructed fixed-time heat operator. -/
theorem operator_eq_heat (t : ℝ≥0) (ht : 0 < t) :
    s.operator t = HeatL2Operator.operator μ (p t) (measurable_slice p hp t ht)
      (hn t ht) (hmass t ht) (C*(t:ℝ)^(-r)) (hu t ht) (hsym t ht) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (s.kernel t ht f).trans
    (HeatL2Operator.operator_ae μ (p t) (measurable_slice p hp t ht)
      (hn t ht) (hmass t ht) (C*(t:ℝ)^(-r)) (hu t ht) (hsym t ht) f).symm

include hp hn hmass hsym hu in
/-- Actual original heat contraction, including the true zero-time identity. -/
theorem norm_apply_le (t : ℝ≥0) (f : Lp ℝ 2 μ) : ‖s.operator t f‖ ≤ ‖f‖ := by
  by_cases ht : 0 < t
  · rw [operator_eq_heat μ p hp hn hmass hsym r C hu s t ht]
    have h := HeatL2Operator.norm_operator_le μ (p t) (measurable_slice p hp t ht)
      (hn t ht) (hmass t ht) (C*(t:ℝ)^(-r)) (hu t ht) (hsym t ht)
    exact (ContinuousLinearMap.le_opNorm _ f).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg f)).trans_eq (one_mul _))
  · have hz : t = 0 := le_antisymm (le_of_not_gt ht) (zero_le : 0 ≤ t)
    simp only [hz,s.zero,ContinuousLinearMap.id_apply,le_refl]

include hp hn hmass hsym hu in
/-- Actual original symmetric Hilbert pairing, including the true zero edge. -/
theorem inner_operator (t : ℝ≥0) (f g : Lp ℝ 2 μ) :
    inner ℝ (s.operator t f) g = inner ℝ f (s.operator t g) := by
  by_cases ht : 0 < t
  · rw [operator_eq_heat μ p hp hn hmass hsym r C hu s t ht]
    exact HeatL2Semigroup.inner_operator μ (p t) (measurable_slice p hp t ht)
      (hn t ht) (hmass t ht) (hsym t ht) (C*(t:ℝ)^(-r)) (hu t ht) f g
  · have hz : t = 0 := le_antisymm (le_of_not_gt ht) (zero_le : 0 ≤ t)
    simp only [hz,s.zero,ContinuousLinearMap.id_apply]
end BCCK.OriginalHeatContraction
