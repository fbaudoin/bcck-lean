module

public import PAM.TensorTimeChronological
public import PAM.OrderedWienerCausal

/-!
# Deterministic past from actual finite-horizon tensor support

Clipping chronological rectangles constructs their finite-horizon restrictions.
Closedness then transports this fact to the original ordered completion. No
stochastic or covariance-diagonal estimate enters the argument.
-/

@[expose] public section

open MeasureTheory Set UniformSpace
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

namespace PAM.TensorTimePast

/-- Clip every endpoint of an actual chronological rectangle at the same horizon. -/
def clip {V : Type*} (r : OrderedWienerCompletion.Rectangle V) (T : ℝ≥0) :
    OrderedWienerCompletion.Rectangle V where
  left i := min (r.left i) T
  right i := min (r.right i) T
  site := r.site
  ordered i := min_le_min_right T (r.ordered i)
  separated i j hij := min_le_min_right T (r.separated i j hij)

/-- Actual simultaneous finite-horizon support of every integration time. -/
def horizon (n : ℕ) (T : ℝ≥0) : Set (Fin n → ℝ≥0) := {s | ∀ i, s i ≤ T}

/-- The deterministic finite-horizon support set is Borel. -/
theorem measurableSet_horizon (n : ℕ) (T : ℝ≥0) : MeasurableSet (horizon n T) := by
  change MeasurableSet {s : Fin n → ℝ≥0 | ∀ i, s i ≤ T}
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter
    (fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const)

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Original rectangle tensors have their literal coordinate-indicator representative. -/
theorem rectangle_ae_eq (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (OrderedWienerCompletion.rectangleTensor G N n r) =ᵐ[TensorTimePower.timePi n]
        (fun s ↦ OrderedWienerTensor.pureHilbert (PicardLiteralSpatial.Spatial G N)
          (fun i ↦ (Ioc (r.left i) (r.right i)).indicator
            (fun _ ↦ CoordinateNoiseIntegral.vector G N (r.site i)) (s i))) := by
  have hc : ∀ᵐ s ∂TensorTimePower.timePi n, ∀ i : Fin n,
      OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i) (s i) =
        (Ioc (r.left i) (r.right i)).indicator
          (fun _ ↦ CoordinateNoiseIntegral.vector G N (r.site i)) (s i) :=
    ae_all_iff.mpr (fun i ↦
      (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin n ↦ HilbertStepEnergy.timeMeasure) i).ae_eq_comp
          (OrderedWienerFirst.cutoff_ae_eq G N (r.left i) (r.right i) (r.site i)))
  filter_upwards [TensorTimePower.realize_pure_ae_eq (PicardLiteralSpatial.Spatial G N) n
    (fun i : Fin n ↦ OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i)), hc]
    with s hs hc
  exact hs.trans (congrArg (OrderedWienerTensor.pureHilbert _) (funext hc))

/-- Clipping endpoints realizes exactly the original product-time horizon restriction. -/
theorem restrict_rectangle (n : ℕ) (T : ℝ≥0)
    (r : OrderedWienerCompletion.Rectangle V) :
    TensorTimeChronological.restrict (TensorTimePower.timePi n)
      (horizon n T) (measurableSet_horizon n T)
      (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
        (OrderedWienerCompletion.rectangleTensor G N n r)) =
      TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
        (OrderedWienerCompletion.rectangleTensor G N n (clip r T)) := by
  apply Lp.ext
  filter_upwards [TensorTimeChronological.restrict_ae_eq (TensorTimePower.timePi n)
    (horizon n T) (measurableSet_horizon n T)
      (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
        (OrderedWienerCompletion.rectangleTensor G N n r)),
    rectangle_ae_eq G N n r, rectangle_ae_eq G N n (clip r T)] with s hs hr hc
  rw [hs, hc]
  by_cases ht : s ∈ horizon n T
  · rw [indicator_of_mem ht, hr]
    congr 1
    funext i
    have hi := ht i
    have he : s i ∈ Ioc (min (r.left i) T) (min (r.right i) T) ↔
        s i ∈ Ioc (r.left i) (r.right i) := by
      simp only [mem_Ioc, min_lt_iff, le_min_iff, not_lt.mpr hi, or_false, hi, and_true]
    simp only [clip]
    by_cases hm : s i ∈ Ioc (r.left i) (r.right i)
    · rw [indicator_of_mem hm, indicator_of_mem (he.mpr hm)]
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (he.mp h))]
  · rw [indicator_of_notMem ht]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬ s i ≤ T := not_forall.mp ht
    symm
    apply norm_eq_zero.mp
    rw [OrderedWienerTensor.pureHilbert, Completion.norm_coe,
      OrderedWienerTensor.norm_pure]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [indicator_of_notMem (show s i ∉ Ioc ((clip r T).left i) ((clip r T).right i)
      from fun h ↦ hi (h.2.trans (min_le_right _ _))), norm_zero]

/-- The deterministic product-time realization of the actual ordered completion. -/
def realize (n : ℕ) : OrderedWienerCompletion.Domain G N n →ₗᵢ[ℝ]
    Lp (OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) n) 2
      (TensorTimePower.timePi n) :=
  (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n).comp
    (OrderedWienerCompletion.tensor G N n)

/-- The realized original deterministic past is a closed subspace. -/
theorem isClosed_realized_past (n : ℕ) (T : ℝ≥0) :
    IsClosed ((realize G N n) ''
      (OrderedWienerCausal.Past G N n T : Set (OrderedWienerCompletion.Domain G N n))) :=
  (realize G N n).isometry.isClosedEmbedding.isClosedMap _
    (OrderedWienerCausal.isClosed_past G N n T)

/-- Every horizon restriction of an actual ordered kernel is realized by an
actual kernel in the original deterministic past. -/
theorem restrict_mem_realized_past (n : ℕ) (T : ℝ≥0)
    (h : OrderedWienerCompletion.Domain G N n) :
    TensorTimeChronological.restrict (TensorTimePower.timePi n)
      (horizon n T) (measurableSet_horizon n T) (realize G N n h) ∈
        (realize G N n) ''
          (OrderedWienerCausal.Past G N n T : Set (OrderedWienerCompletion.Domain G N n)) := by
  let B := (OrderedWienerCausal.Past G N n T).map (realize G N n).toLinearMap
  have hB : IsClosed (B : Set (Lp
      (OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) n) 2
        (TensorTimePower.timePi n))) := isClosed_realized_past G N n T
  change TensorTimeChronological.restrict _ _ _ (realize G N n h) ∈ B
  refine Completion.induction_on h (hB.preimage
    ((TensorTimeChronological.restrict _ _ _).continuous.comp (realize G N n).continuous)) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  change TensorTimeChronological.restrict (TensorTimePower.timePi n)
    (horizon n T) (measurableSet_horizon n T)
    (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (SimpleIntegralCompletion.integral (OrderedWienerCompletion.rawTensor G N n)
        ((SeparationQuotient.mk c : OrderedWienerCompletion.NullQuotient G N n) :
          OrderedWienerCompletion.Domain G N n))) ∈ B
  erw [SimpleIntegralCompletion.integral_mk]
  let c' : OrderedWienerCompletion.Rectangle V →₀ ℝ := c
  change TensorTimeChronological.restrict (TensorTimePower.timePi n)
    (horizon n T) (measurableSet_horizon n T)
    (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (∑ r ∈ c'.support, c' r • OrderedWienerCompletion.rectangleTensor G N n r)) ∈ B
  rw [map_sum, map_sum]
  apply Submodule.sum_mem
  intro r hr
  rw [map_smul, map_smul, restrict_rectangle G N n T r]
  apply Submodule.smul_mem
  refine ⟨OrderedWienerRows.prefixKernel G N n (clip r T),
    OrderedWienerCausal.prefix_mem_past G N n T (clip r T) (fun i _ ↦ min_le_right _ _), ?_⟩
  exact congrArg (TensorTimePower.realize _ n)
    (OrderedWienerRows.tensor_prefix G N n (clip r T))

/-- A genuine ordered kernel with actual a.e. finite-horizon support belongs
to the independently constructed deterministic past, at every order. -/
theorem mem_past_of_supported (n : ℕ) (T : ℝ≥0)
    (h : OrderedWienerCompletion.Domain G N n)
    (hh : ∀ᵐ s ∂TensorTimePower.timePi n,
      s ∉ horizon n T → realize G N n h s = 0) :
    h ∈ OrderedWienerCausal.Past G N n T := by
  have he : TensorTimeChronological.restrict (TensorTimePower.timePi n)
      (horizon n T) (measurableSet_horizon n T) (realize G N n h) = realize G N n h := by
    apply Lp.ext
    filter_upwards [TensorTimeChronological.restrict_ae_eq (TensorTimePower.timePi n)
      (horizon n T) (measurableSet_horizon n T) (realize G N n h), hh] with s hs hh
    rw [hs]
    by_cases ht : s ∈ horizon n T
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, hh ht]
  obtain ⟨k, hk, hkh⟩ := restrict_mem_realized_past G N n T h
  rw [he] at hkh
  exact (realize G N n).injective hkh ▸ hk

end PAM.TensorTimePast
