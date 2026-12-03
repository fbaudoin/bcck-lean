module
public import BCCK.GivenRowRectangles
public import PAM.L2FubiniSectionMeasurability
/-! # Actual time/sample sections of original chronological randomization

The audited generic original L² uncurry sections, genuine pointwise isometry
transports, and the proved original coefficient equivalence identify the
actual randomized row on the SAME time/sample measures. This holds for every
completed deterministic row, and hence every original predictable creation
lift, including prior order zero. No support or adaptation identity is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.GivenRandomizeSections
section Generic
variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (G : PAM.LocallyFiniteGraph.WeightedGraph V) (N : PAM.IntrinsicSimpleIntegral.Noise Ω V P)

private theorem product_sections (n : ℕ)
    (f : Lp (PAM.OrderedWienerCoefficient.Value G N n) 2 PAM.HilbertStepEnergy.timeMeasure) :
    ∀ᵐ t ∂PAM.HilbertStepEnergy.timeMeasure,
      (PAM.OrderedWienerCoefficient.realize G N n (f t) : Ω →
        PAM.SpatialCovarianceHilbert.Hilbert
          (PAM.SpatialCovarianceHilbert.ofGraphNoise G N)) =ᵐ[P]
      (fun ω ↦ PAM.OrderedWienerCoefficient.product G N n f (t, ω)) := by
  have : IsProbabilityMeasure P := N.gaussian.isProbabilityMeasure
  let c := PAM.TensorCompletion.mapLp PAM.HilbertStepEnergy.timeMeasure
    (PAM.OrderedWienerCoefficient.realize G N n) f
  have ht := PAM.TensorCompletion.mapLp_ae_eq PAM.HilbertStepEnergy.timeMeasure
    (PAM.OrderedWienerCoefficient.realize G N n) f
  have hu := PAM.L2Fubini.uncurry_ae_sections P c
  have he : PAM.L2Fubini.uncurry PAM.HilbertStepEnergy.timeMeasure P c =
      PAM.OrderedWienerCoefficient.product G N n f := rfl
  filter_upwards [ht, hu] with t ht hu
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun ω ↦
    congrArg (fun v : Lp _ 2 P ↦ v ω) ht.symm))
    (hu.trans (Filter.Eventually.of_forall (fun ω ↦
      congrArg (fun v : Lp _ 2 (PAM.HilbertStepEnergy.timeMeasure.prod P) ↦ v (t, ω)) he)))
end Generic

section Original
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "SE" => HilbertNoisePresentation.equivalence basis
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Cov" => PAM.SpatialCovarianceHilbert.Hilbert
  (PAM.SpatialCovarianceHilbert.ofGraphNoise G N)

/-- Every actual original randomized row retains its original coefficient at a.e. time/sample. -/
theorem randomize_sections (n : ℕ)
    (f : Lp (GivenChronologicalRows.Value D basis n) 2 PAM.HilbertStepEnergy.timeMeasure) :
    ∀ᵐ t ∂PAM.HilbertStepEnergy.timeMeasure,
      (GivenChronologicalRows.coefficient D basis n (f t) : Ω → H) =ᵐ[P]
        (fun ω ↦ GivenChronologicalRows.randomize D basis n f (t, ω)) := by
  have : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let g := (GivenChronologicalRows.rowEquivalence D basis n).symm f
  have ht := HilbertLpTransport.equivalence_ae
    (E := PAM.OrderedWienerRows.Value G N n) (F := GivenChronologicalRows.Value D basis n)
    PAM.HilbertStepEnergy.timeMeasure
    (GivenChronologicalRows.valueEquivalence D basis n) g
  have he : HilbertLpTransport.equivalence
      (E := PAM.OrderedWienerRows.Value G N n) (F := GivenChronologicalRows.Value D basis n)
      PAM.HilbertStepEnergy.timeMeasure
      (GivenChronologicalRows.valueEquivalence D basis n) g = f :=
    (GivenChronologicalRows.rowEquivalence D basis n).apply_symm_apply f
  have htime : (f : ℝ≥0 → GivenChronologicalRows.Value D basis n) =ᵐ[
      PAM.HilbertStepEnergy.timeMeasure]
      (fun t ↦ GivenChronologicalRows.valueEquivalence D basis n (g t)) :=
    Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun t ↦
      congrArg (fun u : Lp _ 2 PAM.HilbertStepEnergy.timeMeasure ↦ u t) he.symm)) ht
  have hg := product_sections G N n g
  have hm := HilbertLpTransport.equivalence_ae (E := Cov) (F := H) ν SE
    (PAM.OrderedWienerCoefficient.product G N n g)
  have hmap := Measure.ae_ae_eq_curry_of_prod hm
  have hr : GivenChronologicalRows.randomize D basis n f =
      HilbertLpTransport.equivalence (E := Cov) (F := H) ν SE
        (PAM.OrderedWienerCoefficient.product G N n g) := rfl
  filter_upwards [htime, hg, hmap] with t ht hg hm
  have hc := GivenChronologicalRows.coefficient_equivalence D basis n (g t)
  have hct := (congrArg (GivenChronologicalRows.coefficient D basis n) ht).trans hc
  have hsample : (GivenChronologicalRows.coefficient D basis n (f t) : Ω → H) =ᵐ[P]
      (fun ω ↦ SE (PAM.OrderedWienerCoefficient.realize G N n (g t) ω)) :=
    Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun ω ↦
      congrArg (fun v : Lp H 2 P ↦ v ω) hct))
      (HilbertLpTransport.equivalence_ae (E := Cov) (F := H) P SE
        (PAM.OrderedWienerCoefficient.realize G N n (g t)))
  filter_upwards [hsample, hg, hm] with ω hc hg hm
  exact hc.trans ((congrArg SE hg).trans (hm.symm.trans
    (congrArg (fun v : Lp H 2 ν ↦ v (t, ω)) hr.symm)))

/-- Every actual original predictable lift has the constructed coefficient time sections. -/
theorem lift_sections (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :
    ∀ᵐ t ∂PAM.HilbertStepEnergy.timeMeasure,
      (GivenChronologicalRows.coefficient D basis n
        (GivenChronologicalRows.row D basis n h t) :
        Ω → H) =ᵐ[P]
        (fun ω ↦ (GivenChronologicalCreation.lift D basis n h).val (t, ω)) := by
  have he := GivenChronologicalRows.randomize_row D basis n h
  filter_upwards [randomize_sections D basis n
    (GivenChronologicalRows.row D basis n h)] with t ht
  exact ht.trans (Filter.Eventually.of_forall (fun ω ↦
    congrArg (fun v : Lp H 2 ν ↦ v (t, ω)) he))
end Original
end BCCK.GivenRandomizeSections
