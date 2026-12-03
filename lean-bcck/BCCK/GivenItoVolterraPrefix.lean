module

public import BCCK.GivenItoVolterra
public import BCCK.MetricKolmogorovPatching

/-! # Causality of the original continuous Itô process on a common path event -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenItoVolterraPrefix

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "E" => GivenChronologicalCreation.predictableEquivalence D basis
local notation "S" => HilbertNoisePresentation.equivalence basis
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "Input" => GivenChronologicalCreation.Target D
local notation "I" => GivenItoVolterra.process D basis
local notation "window" t => Ioc (0:ℝ≥0) t ×ˢ (univ : Set Ω)

theorem inverse_ae (u : Input) :
    ((E).symm u).val =ᵐ[ν] (fun q ↦ (S).symm (u.val q)) := by
  have h := GivenChronologicalCreation.predictableEquivalence_ae D basis ((E).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h] with q hq
  change u.val q = S (((E).symm u).val q) at hq
  exact ((S).symm_apply_apply _).symm.trans (congrArg (S).symm hq.symm)

theorem fixed_time_congr (u v : Input) (T t : ℝ≥0) (ht : t ≤ T)
    (h : u.val =ᵐ[(ν).restrict (window T)] v.val) :
    I u t =ᵐ[P] I v t := by
  have h' := (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp h
  let F := PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P
  have hc : PAM.PredictableRestriction.horizon F P t ((E).symm u) =
      PAM.PredictableRestriction.horizon F P t ((E).symm v) := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [PAM.PredictableRestriction.horizon_ae_eq F P t ((E).symm u),
      PAM.PredictableRestriction.horizon_ae_eq F P t ((E).symm v),
      inverse_ae D basis u, inverse_ae D basis v, h'] with q hx hy hu hv he
    by_cases hq : q ∈ window t
    · have hqT : q ∈ window T := ⟨⟨hq.1.1, hq.1.2.trans ht⟩, hq.2⟩
      simp only [hx, hy, indicator_of_mem hq, hu, hv, he hqT]; rfl
    · simp only [hx, hy, indicator_of_notMem hq]
  have hv := GivenItoVolterra.process_ae D basis v t
  have hu := GivenItoVolterra.process_ae D basis u t
  change I u t =ᵐ[P] PAM.FullPredictableIntegral.integral G N
    (PAM.PredictableRestriction.horizon F P t ((E).symm u)) at hu
  rw [hc] at hu
  exact hu.trans hv.symm

/-- Two inputs with the same actual prefix give identical continuous Itô paths on
that prefix, for one original full-measure set of samples. -/
theorem process_congr (u v : Input) (T : ℝ≥0)
    (h : u.val =ᵐ[(ν).restrict (window T)] v.val) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, I u t ω = I v t ω := by
  have hEq := MetricKolmogorovAgreement.ae_equal_continuous_modifications
    (fun t : Set.Iic T ↦ I u t) (fun t : Set.Iic T ↦ I v t)
    (ae_of_all _ (fun ω ↦ (GivenItoVolterra.continuous_path D basis u ω).comp continuous_subtype_val))
    (ae_of_all _ (fun ω ↦ (GivenItoVolterra.continuous_path D basis v ω).comp continuous_subtype_val))
    (fun t ↦ fixed_time_congr D basis u v T t t.property h)
  filter_upwards [hEq] with ω hω
  exact fun t ht ↦ hω ⟨t, ht⟩

end BCCK.GivenItoVolterraPrefix
