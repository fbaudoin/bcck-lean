module
public import BCCK.PredictableChronology
public import PAM.HorizonAdapted
/-! # Original predictable temporal support gives genuine original-past measurability

The actual original coefficient transport preserves the finite time horizon.
The already constructed original horizon integral therefore equals the full
integral of a supported input. Its genuine original-past representative and
null-complete natural filtration prove measurability of the actual integral.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.PredictableIntegralSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "SE" => HilbertNoisePresentation.equivalence basis
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P

/-- Actual original temporal support is preserved by the onto coefficient transport. -/
theorem generic_horizon_eq (T : ℝ≥0) (u : GivenChronologicalCreation.Target D)
    (hu : (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u.val =ᵐ[ν] u.val) :
    PAM.PredictableRestriction.horizon
      (PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P) P T
      ((GivenChronologicalCreation.predictableEquivalence D basis).symm u) =
        (GivenChronologicalCreation.predictableEquivalence D basis).symm u := by
  let f := (GivenChronologicalCreation.predictableEquivalence D basis).symm u
  let v := PAM.PredictableRestriction.horizon
    (PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P) P T f
  apply (GivenChronologicalCreation.predictableEquivalence D basis).injective
  change GivenChronologicalCreation.predictableEquivalence D basis v =
    GivenChronologicalCreation.predictableEquivalence D basis f
  apply Subtype.ext
  apply Lp.ext
  have hf := GivenChronologicalCreation.predictableEquivalence_ae D basis f
  have hv := GivenChronologicalCreation.predictableEquivalence_ae D basis v
  have hh := PAM.PredictableRestriction.horizon_ae_eq
    (PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P) P T f
  have hf' : (GivenChronologicalCreation.predictableEquivalence D basis f).val = u.val :=
    congrArg Subtype.val
      ((GivenChronologicalCreation.predictableEquivalence D basis).apply_symm_apply u)
  rw [hf'] at hf
  rw [hf']
  filter_upwards [hv,hf,hh,hu] with q hv hf hh hu
  rw [hv,hh]
  by_cases hq : q ∈ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)
  · rw [indicator_of_mem hq]
    exact hf.symm
  · rw [indicator_of_notMem hq, (SE).map_zero]
    simpa only [indicator_of_notMem hq] using hu

/-- The SAME original integral of a genuinely horizon-supported input is original-past L². -/
theorem aestronglyMeasurable_integral (T : ℝ≥0) (u : GivenChronologicalCreation.Target D)
    (hu : (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u.val =ᵐ[ν] u.val) :
    AEStronglyMeasurable[D.filtration T] (GivenChronologicalCreation.integral D basis u) P := by
  let f := (GivenChronologicalCreation.predictableEquivalence D basis).symm u
  have he : PAM.HorizonStochasticIntegral.atTime G N T f =
      GivenChronologicalCreation.integral D basis u := by
    change PAM.FullPredictableIntegral.integral G N
      (PAM.PredictableRestriction.horizon
        (PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P) P T f) = _
    rw [generic_horizon_eq D basis T u hu]
    rfl
  have hm := PAM.HorizonAdapted.aestronglyMeasurable_atTime G N T f
  rw [he, ← IsonormalFiltration.filtration_eq D basis] at hm
  exact hm
omit [CompleteSpace H] in
/-- The actual null-complete original past preserves chosen AE scalar representatives. -/
theorem measurable_of_aestronglyMeasurable (T : ℝ≥0) (f : Ω → ℝ)
    (hf : AEStronglyMeasurable[D.filtration T] f P) : Measurable[D.filtration T] f := by
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq
    (𝓕 := D.filtration) (μ := P) (hf.measurable_mk hA)
  filter_upwards [hf.ae_eq_mk] with ω hω
  simp only [mem_preimage, hω]

/-- The actual original integral representative is measurable in the source time-T past. -/
theorem measurable_integral (T : ℝ≥0) (u : GivenChronologicalCreation.Target D)
    (hu : (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u.val =ᵐ[ν] u.val) :
    Measurable[D.filtration T] (GivenChronologicalCreation.integral D basis u) :=
  measurable_of_aestronglyMeasurable D T _ (aestronglyMeasurable_integral D basis T u hu)

end BCCK.PredictableIntegralSupport
