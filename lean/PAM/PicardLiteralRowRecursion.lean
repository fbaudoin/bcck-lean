module

public import PAM.OrderedWienerLastFubini
public import PAM.PicardLiteralRowBounds
public import PAM.PicardLiteralLastSlot

/-!
# The completed literal heat kernel is the sum of its causal heat components

The spatial recursion is used only after the last-slot Fubini comparison.
All sections and spatial limits below refer to the actual deterministic kernels.
The only countable index is the support of an original summable graph heat row.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
namespace PAM.PicardLiteralRowRecursion

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The literal tensor-valued section of one concrete last-time heat row. -/
def slice (β : ℝ) (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x y : V)
    (r : ℝ≥0) (s : Fin n → ℝ≥0) :
    OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) (n + 1) :=
  (Ioc 0 T).indicator (fun r ↦ (β * G.heatTransitionKernel ((T : ℝ) - r) x y) •
    TensorTimeLastSlot.appendLast (PicardLiteralSpatial.Spatial G N) n
      (CoordinateNoiseIntegral.vector G N y) (PicardLiteralSum.value G N β f n r y s)) r

/-- Actual a.e. sections identify the heat row with the original spatial prefix series. -/
theorem value_heatRow_ae_eq (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x y : V) :
    ∀ᵐ r ∂HilbertStepEnergy.timeMeasure,
      OrderedWienerLastFubini.value G N n
          (PicardLiteralCreation.heatRow G N β L hL hd f n T x y r)
        =ᵐ[TensorTimePower.timePi n] slice G N β f n T x y r := by
  filter_upwards [OrderedWienerCausal.continuousRow_ae_eq G N n T y
      (fun r ↦ (β * G.heatTransitionKernel ((T : ℝ) - r) x y) •
        PicardLiteralChronological.completed G N β L hL hd f n r y)
      ((PicardLiteralCreation.continuous_heatWeight G β T x y).smul
        (PicardLiteralCreation.continuous_completed G N β L hL hd f n y))] with r hr
  change PicardLiteralCreation.heatRow G N β L hL hd f n T x y r = _ at hr
  rw [hr]
  by_cases hrt : r ∈ Ioc 0 T
  · rw [indicator_of_mem hrt, map_smul, map_smul]
    filter_upwards [Lp.coeFn_smul (β * G.heatTransitionKernel ((T : ℝ) - r) x y)
        (OrderedWienerLastFubini.value G N n (OrderedWienerCausal.tensorVector G N n y
          (PicardLiteralChronological.completed G N β L hL hd f n r y))),
      OrderedWienerLastFubini.value_tensorVector_ae_eq G N n y
        (PicardLiteralChronological.completed G N β L hL hd f n r y),
      PicardLiteralTensor.realize_ordered_ae_eq G N β L hL hd f n r y] with s hs hv hp
    rw [PicardLiteralChronological.tensor_completed] at hv
    simp only [Pi.smul_apply] at hs
    rw [hs, hv, hp]
    simp only [slice, indicator_of_mem hrt]
  · rw [indicator_of_notMem hrt, map_zero]
    filter_upwards [Lp.coeFn_zero (E := OrderedWienerTensor.HilbertPower
      (PicardLiteralSpatial.Spatial G N) (n + 1)) (p := (2 : ℝ≥0∞))
        (μ := TensorTimePower.timePi n)] with s hs
    exact hs.trans (indicator_of_notMem hrt _).symm

/-- A zero static graph heat weight kills every earlier last-time section. -/
theorem slice_eq_zero_of_static_eq_zero (β : ℝ) (f : G.Bounded) (n : ℕ)
    (T r : ℝ≥0) (x y : V) (s : Fin n → ℝ≥0)
    (hy : G.heatTransitionKernel T x y = 0) : slice G N β f n T x y r s = 0 := by
  by_cases hr : r ∈ Ioc 0 T
  · have hp : 0 ≤ G.heatTransitionKernel ((T : ℝ) - r) x y :=
      G.heatTransitionKernel_nonneg _
        (sub_nonneg.mpr (show (r : ℝ) ≤ T from hr.2)) x y
    have hz : G.heatTransitionKernel ((T : ℝ) - r) x y = 0 := by
      apply le_antisymm _ hp
      simpa only [hy, mul_zero] using PicardLiteralBounds.transition_le_static G T
        ((T : ℝ) - r) (sub_nonneg.mpr hr.2) (sub_le_self _ r.coe_nonneg) x y
    simp only [slice, indicator_of_mem hr, hz, mul_zero, zero_smul]
  · exact indicator_of_notMem hr _

/-- The pointwise last-slot recursion is an actual unconditional spatial sum,
away from the null terminal-time boundary. -/
theorem hasSum_slice (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (T r : ℝ≥0) (hrT : r ≠ T) (x : V)
    (s : Fin n → ℝ≥0) :
    HasSum (fun y ↦ slice G N β f n T x y r s)
      (PicardLiteralSum.value G N β f (n + 1) T x (Fin.snoc s r)) := by
  rw [PicardLiteralLastSlot.value_snoc G N β L hL hd f n T r x s]
  by_cases hr : r ∈ Ioc 0 T
  · have hstrict : 0 < r ∧ r < T := ⟨hr.1, lt_of_le_of_ne hr.2 hrT⟩
    simp only [hstrict, true_and, ite_true]
    simpa only [slice, indicator_of_mem hr] using
      (PicardLiteralLastSlot.summable_lastSlice G N β L hL hd f n T r x s hstrict).hasSum
  · have hstrict : ¬ (0 < r ∧ r < T) := fun h ↦ hr ⟨h.1, h.2.le⟩
    simp only [slice, indicator_of_notMem hr, hstrict, ↓reduceIte]
    exact hasSum_zero

/-- Concrete heat components sum in the original deterministic completion to
the independently constructed next literal kernel, at every order. -/
theorem hasSum_heatComponent (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x : V) :
    HasSum (PicardLiteralCreation.heatComponent G N β L hL hd f n T x)
      (PicardLiteralChronological.completed G N β L hL hd f (n + 1) T x) := by
  let S := Function.support (fun y ↦ G.heatTransitionKernel T x y)
  have hS : S.Countable := (G.summable_heatKernel_mass T T.coe_nonneg x).countable_support
  have : Countable S := hS.to_subtype
  let H := PicardLiteralCreation.heatComponent G N β L hL hd f n T x
  let R := PicardLiteralCreation.heatRow G N β L hL hd f n T x
  have hn : Summable (fun y ↦ ‖H y‖) :=
    PicardLiteralRowBounds.summable_norm_heatComponent G N β L hL hd f n T x
  have hrn : Summable (fun y ↦ ‖R y‖) := by
    simpa only [H, R, ← PicardLiteralCreation.realize_heatComponent,
      (OrderedWienerRows.realize G N n).norm_map] using hn
  have hsupport : Function.support R ⊆ S := by
    intro y hy
    by_contra hs
    have hz : G.heatTransitionKernel T x y = 0 := not_ne_iff.mp hs
    apply hy
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hz, mul_zero, zero_mul] using
      PicardLiteralRowBounds.norm_heatRow_le G N β L hL hd f n T x y
  have he : OrderedWienerLastFubini.product G N n (∑' y : S, R y) =
      PicardLiteralSum.kernel G N β f (n + 1) T x := by
    apply TensorTimeLastFubini.product_tsum_eq_of_sections
      (hn := hrn.subtype (fun y ↦ y ∈ S))
      (w := fun y : S ↦ slice G N β f n T x y)
    · exact fun y ↦ value_heatRow_ae_eq G N β L hL hd f n T x y
    · let : NullSingletonClass HilbertStepEnergy.timeMeasure :=
        ⟨HilbertStepLp.timeMeasure_singleton⟩
      have hk := Measure.ae_ae_of_ae_prod
        (((TensorTimeLastFubini.measurePreserving_split n).symm
          (TensorTimeLastFubini.split n)).quasiMeasurePreserving.ae_eq_comp
            (PicardLiteralSum.kernel_ae_eq_value G N β L hL hd f (n + 1) T x))
      filter_upwards [Measure.ae_ne HilbertStepEnergy.timeMeasure T, hk] with r hr hk
      filter_upwards [hk] with s hs
      simp only [Function.comp_apply, TensorTimeLastFubini.split_symm_apply] at hs
      erw [hs]
      have hall := hasSum_slice G N β L hL hd f n T r hr x s
      have hsupp : Function.support (fun y ↦ slice G N β f n T x y r s) ⊆ S := by
        intro y hy
        by_contra hnot
        exact hy (slice_eq_zero_of_static_eq_zero G N β f n T r x y s (not_ne_iff.mp hnot))
      exact (hasSum_subtype_iff_of_support_subset hsupp).mpr hall
  have hsum : (∑' y, H y) =
      PicardLiteralChronological.completed G N β L hL hd f (n + 1) T x := by
    apply (OrderedWienerRows.realize G N n).injective
    apply (OrderedWienerLastFubini.product G N n).injective
    have hh : OrderedWienerRows.realize G N n (∑' y, H y) = ∑' y : S, R y := by
      have hm := (OrderedWienerRows.realize G N n).toContinuousLinearMap.hasSum hn.of_norm.hasSum
      change HasSum (fun y ↦ OrderedWienerRows.realize G N n (H y))
        (OrderedWienerRows.realize G N n (∑' y, H y)) at hm
      simp only [H, PicardLiteralCreation.realize_heatComponent] at hm
      exact hm.tsum_eq.symm.trans (tsum_subtype_eq_of_support_subset hsupport).symm
    rw [hh]
    refine he.trans ?_
    exact ((OrderedWienerLastFubini.product_realize G N n _).trans
      ((congrArg (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) (n + 1))
        (PicardLiteralChronological.tensor_completed G N β L hL hd f (n + 1) T x)).trans
          (PicardLiteralTensor.realize_ordered G N β f (n + 1) T x))).symm
  exact hsum ▸ hn.of_norm.hasSum

/-- Deterministic Fubini rows converge unconditionally to the actual next row. -/
theorem hasSum_heatRow (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x : V) :
    HasSum (PicardLiteralCreation.heatRow G N β L hL hd f n T x)
      (OrderedWienerRows.realize G N n
        (PicardLiteralChronological.completed G N β L hL hd f (n + 1) T x)) := by
  have hs := (OrderedWienerRows.realize G N n).toContinuousLinearMap.hasSum
    (hasSum_heatComponent G N β L hL hd f n T x)
  change HasSum (fun y ↦ OrderedWienerRows.realize G N n
    (PicardLiteralCreation.heatComponent G N β L hL hd f n T x y))
    (OrderedWienerRows.realize G N n
      (PicardLiteralChronological.completed G N β L hL hd f (n + 1) T x)) at hs
  simpa only [PicardLiteralCreation.realize_heatComponent] using hs

variable [μ.IsComplete]

/-- Spatial summation commutes with the actual predictable creation map. -/
theorem hasSum_creation (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x : V) :
    HasSum (fun y ↦ OrderedWienerCreation.lift G N n
      (PicardLiteralCreation.heatComponent G N β L hL hd f n T x y))
      (PicardLiteralCreation.predictable G N β L hL hd f n T x) :=
  (OrderedWienerCreation.lift G N n).toContinuousLinearMap.hasSum
    (hasSum_heatComponent G N β L hL hd f n T x)

/-- Spatial summation commutes with the actual stochastic integral in L². -/
theorem hasSum_integral_heatComponent (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x : V) :
    HasSum (fun y ↦ OrderedWienerCompletion.integral G N (n + 1)
      (PicardLiteralCreation.heatComponent G N β L hL hd f n T x y))
      (OrderedWienerFull.integral G N (n + 1)
        (PicardLiteralTensor.symmetric G N β f (n + 1) T x)) := by
  rw [← PicardLiteralCreation.integral_completed_succ G N β L hL hd f n T x]
  exact (OrderedWienerCompletion.integral G N (n + 1)).toContinuousLinearMap.hasSum
    (hasSum_heatComponent G N β L hL hd f n T x)

end PAM.PicardLiteralRowRecursion
