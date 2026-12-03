module

public import BCCK.GivenItoVolterra

/-! # The original continuous Itô primitive returns the literal elementary increment -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenItoVolterraAtom

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "N" => D.indexedNoise
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "E" => GivenChronologicalCreation.predictableEquivalence D basis
local notation "R" => PAM.ElementaryPredictableLp.rawMap G N
local notation "single" A => Finsupp.single A (1:ℝ)

theorem atom_field_ae (A : PAM.IntrinsicSimpleIntegral.Atom N) :
    (R (single A)).val =ᵐ[ν] (fun q ↦ PAM.ElementarySpatialField.atomField G N A q.1 q.2) := by
  refine (PAM.ElementaryPredictableLp.rawLp_ae_eq G N (single A)).trans ?_
  apply ae_of_all
  intro q
  rw [PAM.ElementarySpatialField.fieldMap, Finsupp.linearCombination_single, one_smul]

theorem terminal (A : PAM.IntrinsicSimpleIntegral.Atom N) (t : ℝ≥0) (ht : A.right ≤ t) :
    GivenItoVolterra.process D basis (E (R (single A))) t =ᵐ[P]
      PAM.IntrinsicSimpleIntegral.atomIntegral N A := by
  let f := R (single A)
  let F := PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P
  have hcut : PAM.PredictableRestriction.horizon F P t f = f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [PAM.PredictableRestriction.horizon_ae_eq F P t f,
      atom_field_ae D A] with q hq ha
    change (PAM.PredictableRestriction.horizon F P t f).val q = f.val q
    change f.val q = _ at ha
    rw [hq, ha]
    by_cases h : q ∈ Ioc (0:ℝ≥0) t ×ˢ (univ : Set Ω)
    · simpa only [indicator_of_mem h] using ha
    · have hi : q.1 ∉ Ioc A.left A.right := fun hi ↦
        h ⟨⟨(show (0:ℝ≥0) ≤ A.left from bot_le).trans_lt hi.1, hi.2.trans ht⟩, mem_univ _⟩
      simp only [indicator_of_notMem h, PAM.ElementarySpatialField.atomField,
        PAM.PredictableStep.step, indicator_of_notMem hi, zero_smul]
  have h := GivenItoVolterra.process_ae D basis (E f) t
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  change GivenItoVolterra.process D basis (E f) t =ᵐ[P]
    PAM.FullPredictableIntegral.integral G N (PAM.PredictableRestriction.horizon F P t f) at h
  rw [hcut, show f = R (single A) from rfl, PAM.FullPredictableIntegral.integral_rawMap] at h
  refine h.trans ((PAM.IntrinsicSimpleIntegral.integralMap_ae_eq N (single A)).trans ?_)
  apply ae_of_all
  intro ω
  rw [PAM.IntrinsicSimpleIntegral.rawIntegralMap, Finsupp.linearCombination_single, one_smul]

end BCCK.GivenItoVolterraAtom
