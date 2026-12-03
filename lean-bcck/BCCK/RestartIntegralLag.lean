module
public import BCCK.RestartLagTarget
public import BCCK.RestartIntrinsicLag

/-! The same source Itô integral commutes with actual additive time translation. -/

@[expose] public section
open MeasureTheory Set Filter PAM
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartIntegralLag

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
    (D : IsonormalData.Data H Ω P) (a : ℝ≥0)
    {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "S" => TemporalExtension.shift (a:ℝ) a.property
local notation "D'" => IsonormalTimeTransport.data D (S)
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "E" => HilbertNoisePresentation.equivalence basis
local notation "N" => D.indexedNoise
local notation "N'" => (D').indexedNoise
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure
local notation "μ" => (ν).prod P
local notation "A" => Ioi a ×ˢ (univ : Set Ω)
local notation "hA" => measurableSet_Ioi.prod MeasurableSet.univ

private def simple (D₀ : IsonormalData.Data H Ω P) (r : IntrinsicSimpleIntegral.Raw D₀.indexedNoise) :
    GivenChronologicalCreation.Target D₀ :=
  GivenChronologicalCreation.predictableEquivalence D₀ basis
    (ElementaryPredictableLp.rawMap G D₀.indexedNoise r)

private theorem simple_ae (D₀ : IsonormalData.Data H Ω P) (r : IntrinsicSimpleIntegral.Raw D₀.indexedNoise) :
    (simple basis D₀ r).val =ᵐ[μ]
      (fun q ↦ E (ElementarySpatialField.fieldMap G D₀.indexedNoise r q.1 q.2)) := by
  have h₁ := GivenChronologicalCreation.predictableEquivalence_ae D₀ basis
    (ElementaryPredictableLp.rawMap G D₀.indexedNoise r)
  have h₂ := ElementaryPredictableLp.rawLp_ae_eq G D₀.indexedNoise r
  filter_upwards [h₁,h₂] with q h₁ h₂
  change (simple basis D₀ r).val q = E (ElementaryPredictableLp.rawLp G D₀.indexedNoise r q) at h₁
  rw [h₁,h₂]

private theorem simple_shift (r : IntrinsicSimpleIntegral.Raw N') :
    RestartLagTarget.shift D a (simple basis (D') r) =
      simple basis D (RestartIntrinsicLag.raw D a basis r) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply Subtype.ext
  apply Lp.ext
  have hS := (ae_restrict_iff' hA).mp
    ((RestartLagLp.preserving_product P a).quasiMeasurePreserving.ae_eq_comp (simple_ae basis (D') r))
  filter_upwards [RestartLagTarget.shift_ae D a (simple basis (D') r),
    simple_ae basis D (RestartIntrinsicLag.raw D a basis r),hS] with q h₁ h₂ hS
  rw [h₁,h₂,RestartIntrinsicLag.rawField_at D a basis r]
  by_cases hq : a < q.1
  · have hq' : q ∈ (A) := ⟨hq,mem_univ _⟩
    rw [indicator_of_mem hq',ite_eq_left hq]
    exact hS hq'
  · have hq' : q ∉ (A) := fun h ↦ hq h.1
    rw [indicator_of_notMem hq',ite_eq_right hq]

private theorem integral_simple (D₀ : IsonormalData.Data H Ω P)
    (r : IntrinsicSimpleIntegral.Raw D₀.indexedNoise) :
    GivenChronologicalCreation.integral D₀ basis (simple basis D₀ r) =
      IntrinsicSimpleIntegral.integralMap D₀.indexedNoise r := by
  unfold simple
  change FullPredictableIntegral.integral G D₀.indexedNoise
    ((GivenChronologicalCreation.predictableEquivalence D₀ basis).symm
      (GivenChronologicalCreation.predictableEquivalence D₀ basis
        (ElementaryPredictableLp.rawMap G D₀.indexedNoise r))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, FullPredictableIntegral.integral_rawMap]

/-- Exact equality of the original completed stochastic integrals under
additive shift, with no restriction on the original predictable class. -/
theorem integral_shift (f : GivenChronologicalCreation.Target (D')) :
    GivenChronologicalCreation.integral D basis (RestartLagTarget.shift D a f) =
      GivenChronologicalCreation.integral (D') basis f := by
  let F := (GivenChronologicalCreation.integral D basis).toContinuousLinearMap.comp
    (RestartLagTarget.shift D a).toContinuousLinearMap
  let J := (GivenChronologicalCreation.predictableEquivalence (D') basis)
  let K := (GivenChronologicalCreation.integral (D') basis).toContinuousLinearMap
  have h : (F.comp J.toLinearIsometry.toContinuousLinearMap : ElementaryPredictableLp.Target G N' → Lp ℝ 2 P) =
      K.comp J.toLinearIsometry.toContinuousLinearMap := by
    apply (FullPredictableIntegral.denseRange_rawMap G N').equalizer
      (F.comp J.toLinearIsometry.toContinuousLinearMap).continuous (K.comp J.toLinearIsometry.toContinuousLinearMap).continuous
    funext r
    change GivenChronologicalCreation.integral D basis (RestartLagTarget.shift D a (simple basis (D') r)) =
      GivenChronologicalCreation.integral (D') basis (simple basis (D') r)
    rw [simple_shift,integral_simple,integral_simple]
    apply Lp.ext
    exact (IntrinsicSimpleIntegral.integralMap_ae_eq N _).trans
      ((RestartIntrinsicLag.rawIntegral_ae D a basis r).trans
        (IntrinsicSimpleIntegral.integralMap_ae_eq N' _).symm)
  have he := congrFun h (J.symm f)
  change F (J (J.symm f)) = K (J (J.symm f)) at he
  rw [J.apply_symm_apply] at he
  exact he

end BCCK.RestartIntegralLag
