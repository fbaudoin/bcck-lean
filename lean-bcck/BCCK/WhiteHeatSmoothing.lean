module

public import BCCK.SourceHeatKernelProperties
public import BCCK.TemporalContractionLift
public import BCCK.TensorContractionPower
public import BCCK.WhiteNoiseSpace

/-! # Actual all-order white smoothing from the original spatial heat operators -/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal Topology
noncomputable section
namespace BCCK.WhiteHeatSmoothing

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
local notation "H" => Lp ℝ 2 μ
local notation "Q" => WhiteNoiseSpace.Space μ

include k hu in
theorem norm_original_le (t : ℝ≥0) : ‖s.operator t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · have htp : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
    have he : s.operator t =
        HeatL2Operator.atTime μ p k.measurable k.nonneg k.mass k.symmetric r C hu t htp := by
      apply ContinuousLinearMap.ext
      intro u
      exact Lp.ext ((s.kernel t ht u).trans
        (HeatL2Operator.atTime_ae μ p k.measurable k.nonneg k.mass k.symmetric r C hu t htp u).symm)
    rw [he]
    exact HeatL2Operator.norm_atTime_le μ p k.measurable k.nonneg k.mass k.symmetric r C hu t htp
  · rw [show t = 0 from le_antisymm (not_lt.mp ht) (zero_le), s.zero]
    exact ContinuousLinearMap.norm_id_le

omit [SFinite μ] in
def temporal (t : ℝ≥0) : Q →L[ℝ] Q := TemporalContractionLift.operator (s.operator t)

omit [SFinite μ] in
theorem temporal_ae (t : ℝ≥0) (u : Q) :
    temporal μ p s t u =ᵐ[TemporalNoise.timeMeasure] fun a ↦ s.operator t (u a) :=
  TemporalContractionLift.operator_ae (s.operator t) u

include k hu in
theorem norm_temporal_le (t : ℝ≥0) : ‖temporal μ p s t‖ ≤ 1 :=
  (TemporalContractionLift.norm_operator_le (s.operator t)).trans
    (norm_original_le μ p k s r C hu t)

omit [SFinite μ] in
theorem temporal_zero : temporal μ p s 0 = ContinuousLinearMap.id ℝ Q := by
  rw [temporal, s.zero, TemporalContractionLift.operator_id]

include k hu in
theorem continuous_temporal (u : Q) : Continuous (fun t ↦ temporal μ p s t u) :=
  TemporalContractionLift.continuous_orbit s.operator (norm_original_le μ p k s r C hu) s.continuous u

omit [SFinite μ] in
def symmetric (t : ℝ≥0) (n : ℕ) :
    PAM.OrderedWienerTensor.SymmetricPower Q n →L[ℝ] PAM.OrderedWienerTensor.SymmetricPower Q n :=
  TensorContractionPower.symmetric (temporal μ p s t) n

include k hu in
theorem norm_symmetric_le (t : ℝ≥0) (n : ℕ) : ‖symmetric μ p s t n‖ ≤ 1 :=
  TensorContractionPower.norm_symmetric_le _ (norm_temporal_le μ p k s r C hu t) n

include k hu in
theorem continuous_symmetric (n : ℕ) (u : PAM.OrderedWienerTensor.SymmetricPower Q n) :
    Continuous (fun t ↦ symmetric μ p s t n u) :=
  (TensorContractionPower.continuous_orbit (temporal μ p s)
    (norm_temporal_le μ p k s r C hu) (continuous_temporal μ p k s r C hu) n u.val).subtype_mk _

omit [SFinite μ] in
theorem symmetric_zero (n : ℕ) :
    symmetric μ p s 0 n = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change TensorContractionPower.operator (temporal μ p s 0) n u.val = u.val
  rw [temporal_zero, TensorContractionPower.operator_id, ContinuousLinearMap.id_apply]

end BCCK.WhiteHeatSmoothing
