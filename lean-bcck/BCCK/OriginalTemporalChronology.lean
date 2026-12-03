module
public import BCCK.TemporalTensorRealization
public import BCCK.GivenChronologicalCreation
public import PAM.TensorTimeChronological
/-! # Original positive-time chronological tensor support

Chronological support is transported through the genuine nonnegative-to-positive-real
measure equivalence. For every positive order, supported original temporal tensors
belong to the actual completed chronological range on the unchanged given noise.
The only reused Picard-named order lemma concerns finite strict monotonicity;
no graph heat dynamics or physical point-evaluation vectors enter this construction.
-/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.OriginalTemporalChronology
open PAM.OrderedWienerTensor
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "E" => TemporalTensorRealization.equivalence H

def nnTensor (n : ℕ) : HilbertPower (TemporalNoise.Space H) n ≃ₗᵢ[ℝ]
    HilbertPower (PAM.TensorTimePower.TimeSpace H) n :=
  HilbertTensorTransport.completedEquivalence (PositiveTimeL2Equivalence.equivalence H).symm n

def nnRealization (n : ℕ) : HilbertPower (TemporalNoise.Space H) n →ₗᵢ[ℝ]
    Lp (HilbertPower H n) 2 (PAM.TensorTimePower.timePi n) :=
  (PAM.TensorTimePower.realize H n).comp (nnTensor H n).toLinearIsometry

theorem read_eq (n : ℕ) (h : HilbertPower (TemporalNoise.Space H) n) :
    E n h = PositiveTimePiL2Equivalence.equivalence (HilbertPower H n) n
      (nnRealization H n h) := rfl

theorem nn_ae (n : ℕ) (h : HilbertPower (TemporalNoise.Space H) n) :
    nnRealization H n h =ᵐ[PAM.TensorTimePower.timePi n]
      (fun s ↦ E n h (PositiveTimePiL2Equivalence.toReal n s)) := by
  have he := congrArg (PositiveTimePiL2Equivalence.equivalence (HilbertPower H n) n).symm
    (read_eq H n h)
  have he' : (PositiveTimePiL2Equivalence.equivalence (HilbertPower H n) n).symm (E n h) =
      nnRealization H n h := he.trans ((PositiveTimePiL2Equivalence.equivalence
        (HilbertPower H n) n).symm_apply_apply _)
  rw [← he']
  exact PositiveTimePiL2Equivalence.equivalence_symm_ae (HilbertPower H n) n (E n h)

def supported (n : ℕ) : Submodule ℝ (HilbertPower (TemporalNoise.Space H) n) :=
  (PAM.TensorTimeChronological.supported H n).comap (nnRealization H n).toLinearMap

theorem isClosed_supported (n : ℕ) :
    IsClosed (supported H n : Set (HilbertPower (TemporalNoise.Space H) n)) :=
  (PAM.TensorTimeChronological.isClosed_supported H n).preimage (nnRealization H n).continuous

theorem supported_of_real (n : ℕ) (h : HilbertPower (TemporalNoise.Space H) n)
    (hsupport : ∀ᵐ s ∂TM n, ¬StrictMono s → E n h s = 0) : h ∈ supported H n := by
  apply (PAM.TensorTimeChronological.mem_supported_iff H n _).mpr
  have hp :=
    (PositiveTimePiL2Equivalence.measurePreserving_toReal n).quasiMeasurePreserving.ae hsupport
  filter_upwards [nn_ae H n h, hp] with s hs hp hnot
  apply hs.trans
  apply hp
  intro hmono
  apply hnot
  intro i j hij
  have hi := hmono hij
  change (s i : ℝ) < (s j : ℝ) at hi
  exact_mod_cast hi

theorem nn_average (n : ℕ) (h : HilbertPower (TemporalNoise.Space H) n) :
    nnRealization H n (PAM.OrderedWienerTensor.average (TemporalNoise.Space H) n h) =
      PAM.TensorTimePermutation.average H n (nnRealization H n h) := by
  change PAM.TensorTimePower.realize H n
    (HilbertTensorTransport.completedMap _ n (PAM.OrderedWienerTensor.average _ n h)) = _
  rw [HilbertTensorTransport.completedMap_average]
  exact PAM.TensorTimePermutation.realize_average H n _

theorem average_injective (n : ℕ) (f g : HilbertPower (TemporalNoise.Space H) n)
    (hf : f ∈ supported H n) (hg : g ∈ supported H n)
    (he : PAM.OrderedWienerTensor.average (TemporalNoise.Space H) n f =
      PAM.OrderedWienerTensor.average (TemporalNoise.Space H) n g) : f = g := by
  apply (nnRealization H n).injective
  exact PAM.TensorTimeChronological.average_injective H n _ _ hf hg
    ((nn_average H n f).symm.trans ((congrArg (nnRealization H n) he).trans (nn_average H n g)))

section Complete
variable [CompleteSpace H]

omit [CompleteSpace H] in
theorem rectangle_supported (k : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    GivenChronologicalCreation.rectangle k r ∈ supported H k := by
  apply supported_of_real H k
  have hc : ∀ᵐ a ∂TM k, ∀ i : Fin k,
      ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i) (a i) =
        (Ioc (r.left i : ℝ) (r.right i)).indicator (fun _ ↦ r.site i) (a i) :=
    ae_all_iff.mpr (fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ TemporalNoise.timeMeasure) i).ae_eq_comp
        (ElementaryTemporalIntegral.interval_ae (r.left i) (r.right i) (r.site i)))
  filter_upwards [TemporalTensorRealization.equivalence_pure_ae H k
    (fun i ↦ ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i)), hc]
    with a ha hc hnot
  change E k (pureHilbert (TemporalNoise.Space H) _) a = 0
  rw [ha]
  by_contra hne
  have hall : ∀ i : Fin k, a i ∈ Ioc (r.left i : ℝ) (r.right i) := by
    intro i
    by_contra hi
    have hz := (hc i).trans (Set.indicator_of_notMem hi _)
    apply hne
    apply norm_eq_zero.mp
    rw [pureHilbert, Completion.norm_coe, norm_pure]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, norm_zero])
  apply hnot
  intro i j hij
  have hs : (r.right i : ℝ) ≤ (r.left j : ℝ) := by exact_mod_cast r.separated i j hij
  exact (hall i).2.trans_lt (hs.trans_lt (hall j).1)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "Aux" => (HilbertNoisePresentation.unitMass : PAM.LocallyFiniteGraph.WeightedGraph H)
local notation "N" => D.indexedNoise
local notation "TE" => GivenHilbertWienerFirst.temporalEquivalence D basis

theorem completed_supported (k : ℕ) (h : PAM.OrderedWienerCompletion.Domain Aux N k) :
    GivenChronologicalCreation.tensor D basis k h ∈ supported H k := by
  let A := (supported H k).comap (GivenChronologicalCreation.tensor D basis k).toLinearMap
  have hA : IsClosed (A : Set (PAM.OrderedWienerCompletion.Domain Aux N k)) :=
    (isClosed_supported H k).preimage (GivenChronologicalCreation.tensor D basis k).continuous
  change h ∈ A
  refine Completion.induction_on h hA ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  change GivenChronologicalCreation.tensor D basis k _ ∈ supported H k
  erw [GivenChronologicalCreation.tensor_mk]
  let c' : PAM.OrderedWienerCompletion.Rectangle H →₀ ℝ := c
  change (∑ r ∈ c'.support, c' r • GivenChronologicalCreation.rectangle k r) ∈ supported H k
  exact Submodule.sum_mem _ (fun r _ ↦ Submodule.smul_mem _ _ (rectangle_supported H k r))

theorem exists_completed {k : ℕ} (hk : 0 < k) (f : HilbertPower (TemporalNoise.Space H) k)
    (hf : f ∈ supported H k) :
    ∃ g : PAM.OrderedWienerCompletion.Domain Aux N k,
      GivenChronologicalCreation.tensor D basis k g = f := by
  let s : SymmetricPower (TemporalNoise.Space H) k :=
    ⟨PAM.OrderedWienerTensor.average _ k f, average_mem _ f⟩
  obtain ⟨g, hg⟩ := PAM.OrderedWienerChronologicalDensity.exists_ordered_preimage Aux N hk
    (HilbertWienerTransport.kernelEquivalence D basis k s)
  refine ⟨g, average_injective H k _ f (completed_supported H D basis k g) hf ?_⟩
  rw [← GivenChronologicalCreation.tensor_average D basis k g, hg]
  change HilbertTensorTransport.completedMap (TE).toLinearIsometry k
    (HilbertTensorTransport.completedMap (TE).symm.toLinearIsometry k
      (PAM.OrderedWienerTensor.average _ k f)) = _
  simpa only [LinearIsometryEquiv.symm_symm] using
    HilbertTensorTransport.completedMap_inverse (TE).symm k
      (PAM.OrderedWienerTensor.average _ k f)
end Complete

end BCCK.OriginalTemporalChronology
