module
public import BCCK.SampleL2TimeSections
public import BCCK.GivenRandomizeSections
public import BCCK.IsometricRandomization
/-!
# Canonical original time/spatial sample sections of chronological lifts

An actual spatial L² isometry and the original given noise produce a genuine
sample-L²-valued reader of the original NN-time/sample Hilbert fields. Its
completed chronological lifts retain actual deterministic-row product sections.
Both Fubini readers are canonical product realizations.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.GivenSpatialTimeSections
variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure

/-- Actual isometric original time/sample/spatial reordering after the given J. -/
def read : Lp H 2 ((ν).prod P) →ₗᵢ[ℝ] Lp (Lp ℝ 2 P) 2 ((ν).prod μ) :=
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  (SampleL2Sections.equivalence ν P μ).toLinearIsometry.comp
    (HilbertFieldRealization.nested ((ν).prod P) μ J)

omit [CompleteSpace H] [P.IsComplete] in
/-- The canonical sample classes retain the actual jointly measurable original
scalar product realization. -/
theorem read_sections (u : Lp H 2 ((ν).prod P)) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    ∀ᵐ q ∂(ν).prod μ, (read μ J D u q : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ HilbertFieldRealization.product ((ν).prod P) μ J u ((q.1,ω),q.2)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact SampleL2Sections.sections ν P μ (HilbertFieldRealization.nested ((ν).prod P) μ J u)

/-- The canonical reader of the actual original chronological predictable lift. -/
def lift (n : ℕ) : GivenChronologicalCreation.Kernel D basis (n+1) →ₗᵢ[ℝ]
    Lp (Lp ℝ 2 P) 2 ((ν).prod μ) :=
  (read μ J D).comp ((Submodule.subtypeₗᵢ (GivenChronologicalCreation.Target D)).comp
    (GivenChronologicalCreation.lift D basis n))

/-- Genuine original class-valued time sections give the actual randomized
spatial product image; joint evaluation of arbitrary nested representatives is
not used. -/
theorem lift_sections (n : ℕ) (K : GivenChronologicalCreation.Kernel D basis (n+1)) :
    ∀ᵐ t ∂ν, ∀ᵐ z ∂μ,
      (lift μ J D basis n K (t,z) : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ IsometricRandomization.Original.product μ J D basis n
        (GivenChronologicalRows.row D basis n K t) (z,ω)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let f := HilbertFieldRealization.nested ((ν).prod P) μ J
    (GivenChronologicalCreation.lift D basis n K).val
  let c := fun t ↦ HilbertFieldRealization.nested P μ J
    (GivenChronologicalRows.coefficient D basis n
      (GivenChronologicalRows.row D basis n K t))
  have hu := GivenRandomizeSections.lift_sections D basis n K
  have hf := Measure.ae_ae_of_ae_prod
    (HilbertFieldRealization.nestedLinear_ae ((ν).prod P) μ J
      (GivenChronologicalCreation.lift D basis n K).val)
  have hc : ∀ᵐ t ∂ν, (c t : Ω → Lp ℝ 2 μ) =ᵐ[P] (fun ω ↦ f (t,ω)) := by
    filter_upwards [hu,hf] with t ht hf
    have hct := HilbertFieldRealization.nestedLinear_ae P μ J
      (GivenChronologicalRows.coefficient D basis n
      (GivenChronologicalRows.row D basis n K t))
    filter_upwards [hct,ht,hf] with ω hc ht hf
    exact hc.trans ((congrArg J ht).trans hf.symm)
  have hs := SampleL2TimeSections.of_time_sections ν P μ f c hc
  change ∀ᵐ t ∂ν, ∀ᵐ z ∂μ,
    (SampleL2Sections.equivalence ν P μ f (t,z) : Ω → ℝ) =ᵐ[P] _
  filter_upwards [hs] with t ht
  have he := IsometricRandomization.Original.coefficient_eq μ J D basis n
    (GivenChronologicalRows.row D basis n K t)
  filter_upwards [ht] with z hz
  exact hz.trans (Filter.Eventually.of_forall (fun ω ↦
    congrArg (fun f : Lp ℝ 2 (μ.prod P) ↦ f (z,ω)) he.symm))
end BCCK.GivenSpatialTimeSections
