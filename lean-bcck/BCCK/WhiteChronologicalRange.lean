module

public import BCCK.WhiteTensorChronology
public import BCCK.GivenChronologicalCreation

/-! # Actual original white chronological rectangle-range recovery

Literal white interval representatives show that every completed original
chronological rectangle tensor is physically supported. Proved symmetric
chronological density and actual average injectivity give the converse.
-/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section

set_option maxHeartbeats 6400000
set_option maxRecDepth 4096
namespace BCCK.WhiteChronologicalRange
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "H" => Lp ℝ 2 μ
local notation "T" => WhiteNoiseSpace.Space μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "E" => WhiteHeatTensor.equivalence μ
local notation "W" => WhiteProductNoise.equivalence μ

/-- Literal original white interval field, with the original spatial L² representative. -/
theorem interval_physical (a b : ℝ≥0) (v : H) :
    W (ElementaryTemporalIntegral.interval a b v) =ᵐ[WhiteHeatChainMeasure.base μ]
      (fun q ↦ (Ioc (a : ℝ) b).indicator (fun _ ↦ v q.2) q.1) :=
  NestedL2Rectangles.embedding_indicator_ae TemporalNoise.timeMeasure μ measurableSet_Ioc
    (ElementaryTemporalIntegral.timeMeasure_Ioc_ne_top a b) v

/-- Every pure source tensor retains the literal product of original white scalar fields. -/
theorem pure_physical (k : ℕ) (f : Fin k → T) :
    E k (pureHilbert T f) =ᵐ[P k] (fun w ↦ ∏ i, W (f i) (w i)) := by
  change FiniteProductL2Tensor.equivalence (WhiteHeatChainMeasure.base μ) k
    (HilbertTensorTransport.completedMap (W).toLinearIsometry k (pureHilbert T f)) =ᵐ[P k] _
  rw [HilbertTensorTransport.completedMap_pure]
  exact FiniteProductL2Tensor.equivalence_pure_ae (WhiteHeatChainMeasure.base μ) k _

/-- Actual separated interval tensors have genuine physical chronological support. -/
theorem rectangle_supported (k : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    GivenChronologicalCreation.rectangle k r ∈ WhiteTensorChronology.supported μ k := by
  apply (WhiteTensorChronology.mem_supported_iff μ k _).mpr
  have hc : ∀ᵐ w ∂P k, ∀ i : Fin k,
      W (ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i)) (w i) =
        (Ioc (r.left i : ℝ) (r.right i)).indicator (fun _ ↦ r.site i (w i).2) (w i).1 :=
    ae_all_iff.mpr (fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ WhiteHeatChainMeasure.base μ) i).ae_eq_comp
        (interval_physical μ (r.left i) (r.right i) (r.site i)))
  filter_upwards [pure_physical μ k
    (fun i ↦ ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i)), hc]
      with w hw hc hnot
  change E k (pureHilbert T _) w = 0
  rw [hw]
  by_contra hne
  have hall : ∀ i : Fin k, (w i).1 ∈ Ioc (r.left i : ℝ) (r.right i) := by
    intro i
    by_contra hi
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hc i).trans (Set.indicator_of_notMem hi _))
  apply hnot
  intro i j hij
  have hs : (r.right i : ℝ) ≤ (r.left j : ℝ) := by exact_mod_cast r.separated i j hij
  exact (hall i).2.trans_lt (hs.trans_lt (hall j).1)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

local notation "G" => (HilbertNoisePresentation.unitMass :
  PAM.LocallyFiniteGraph.WeightedGraph (Lp ℝ 2 μ))
local notation "N" => D.indexedNoise
local notation "TE" => GivenHilbertWienerFirst.temporalEquivalence D basis

/-- Every original covariance-null completed chronological rectangle tensor is physically supported. -/
theorem completed_supported (k : ℕ) (h : PAM.OrderedWienerCompletion.Domain G N k) :
    GivenChronologicalCreation.tensor D basis k h ∈ WhiteTensorChronology.supported μ k := by
  let A := (WhiteTensorChronology.supported μ k).comap
    (GivenChronologicalCreation.tensor D basis k).toLinearMap
  have hA : IsClosed (A : Set (PAM.OrderedWienerCompletion.Domain G N k)) :=
    (WhiteTensorChronology.isClosed_supported μ k).preimage
      (GivenChronologicalCreation.tensor D basis k).continuous
  change h ∈ A
  refine Completion.induction_on h hA ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  change GivenChronologicalCreation.tensor D basis k _ ∈ WhiteTensorChronology.supported μ k
  erw [GivenChronologicalCreation.tensor_mk]
  let c' : PAM.OrderedWienerCompletion.Rectangle H →₀ ℝ := c
  change (∑ r ∈ c'.support, c' r • GivenChronologicalCreation.rectangle k r) ∈
    WhiteTensorChronology.supported μ k
  exact Submodule.sum_mem _ (fun r _ ↦ Submodule.smul_mem _ _ (rectangle_supported μ k r))

/-- Actual physical chronological support gives an actual original completed rectangle preimage. -/
theorem exists_completed {k : ℕ} (hk : 0 < k) (f : HilbertPower T k)
    (hf : f ∈ WhiteTensorChronology.supported μ k) :
    ∃ g : PAM.OrderedWienerCompletion.Domain G N k, GivenChronologicalCreation.tensor D basis k g = f := by
  let s : SymmetricPower T k := ⟨average T k f, average_mem T f⟩
  obtain ⟨g, hg⟩ := PAM.OrderedWienerChronologicalDensity.exists_ordered_preimage G N hk
    (HilbertWienerTransport.kernelEquivalence D basis k s)
  refine ⟨g, WhiteTensorChronology.average_injective μ k _ f (completed_supported μ D basis k g) hf ?_⟩
  rw [← GivenChronologicalCreation.tensor_average D basis k g, hg]
  change HilbertTensorTransport.completedMap (TE).toLinearIsometry k
    (HilbertTensorTransport.completedMap (TE).symm.toLinearIsometry k (average T k f)) = _
  simpa only [LinearIsometryEquiv.symm_symm] using
    HilbertTensorTransport.completedMap_inverse (TE).symm k (average T k f)


end BCCK.WhiteChronologicalRange
