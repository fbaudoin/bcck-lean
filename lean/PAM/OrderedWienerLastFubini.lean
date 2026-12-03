module

public import PAM.TensorTimeLastFubini
public import PAM.OrderedWienerCausal
public import PAM.PicardLiteralSpatial

/-!
# Last-slot Fubini comparison for the original ordered completion

The comparison starts with the original chronological rectangles, retains their
prefix order, and extends through the original covariance-null completion.
There is no heat-kernel estimate or pointwise covariance bound in this module.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped TensorProduct NNReal ENNReal
noncomputable section
set_option maxHeartbeats 800000
namespace PAM.OrderedWienerLastFubini

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Realize the actual deterministic Hilbert prefix in its full product-time space. -/
def prefixRealize (n : ℕ) : OrderedWienerCompletion.Hilbert G N n →ₗᵢ[ℝ]
    Lp (OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) n) 2
      (TensorTimePower.timePi n) :=
  (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n).comp
    (LinearMap.range (OrderedWienerCompletion.tensor G N n).toLinearMap).subtypeₗᵢ

/-- The deterministic row's value realization with its earlier chronological prefix. -/
def value (n : ℕ) : OrderedWienerRows.Value G N n →ₗᵢ[ℝ]
    Lp (OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) (n + 1)) 2
      (TensorTimePower.timePi n) :=
  TensorTimeLastFubini.value (PicardLiteralSpatial.Spatial G N) n (prefixRealize G N n)

/-- The full deterministic product-time realization of a last-time row. -/
def product (n : ℕ) : Lp (OrderedWienerRows.Value G N n) 2
    HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) (n + 1)) 2
        (TensorTimePower.timePi (n + 1)) :=
  TensorTimeLastFubini.product (PicardLiteralSpatial.Spatial G N) n (prefixRealize G N n)

/-- Literal pointwise value for a vector tensored with an original completed prefix. -/
theorem value_tensorVector_ae_eq (n : ℕ) (y : V)
    (h : OrderedWienerCompletion.Domain G N n) :
    value G N n (OrderedWienerCausal.tensorVector G N n y h) =ᵐ[TensorTimePower.timePi n]
      (fun s ↦ TensorTimeLastSlot.appendLast (PicardLiteralSpatial.Spatial G N) n
        (CoordinateNoiseIntegral.vector G N y)
        (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
          (OrderedWienerCompletion.tensor G N n h) s)) :=
  TensorTimeLastFubini.value_tmul_ae_eq _ n (prefixRealize G N n) _ _

/-- Original rectangle rows agree with the full tensor-time realization. -/
theorem product_step (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    product G N n (OrderedWienerRows.step G N n r) =
      TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) (n + 1)
        (OrderedWienerCompletion.rectangleTensor G N (n + 1) r) := by
  let S := PicardLiteralSpatial.Spatial G N
  let h := OrderedWienerCompletion.hilbertEquiv G N n
    (OrderedWienerRows.prefixKernel G N n r)
  let v := CoordinateNoiseIntegral.vector G N (r.site n)
  let k := TensorTimePower.realize S (n + 1)
    (OrderedWienerCompletion.rectangleTensor G N (n + 1) r)
  have hk : k =ᵐ[TensorTimePower.timePi (n + 1)] (fun s ↦
      OrderedWienerTensor.pureHilbert S (fun i : Fin (n + 1) ↦
        OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i) (s i))) :=
    TensorTimePower.realize_pure_ae_eq S (n + 1) _
  have hp : prefixRealize G N n h =ᵐ[TensorTimePower.timePi n] (fun s ↦
      OrderedWienerTensor.pureHilbert S (fun i : Fin n ↦
        OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i) (s i))) := by
    change TensorTimePower.realize S n
      (OrderedWienerCompletion.tensor G N n (OrderedWienerRows.prefixKernel G N n r)) =ᵐ[_] _
    rw [OrderedWienerRows.tensor_prefix]
    exact TensorTimePower.realize_pure_ae_eq S n _
  have hfull := Measure.ae_ae_of_ae_prod
    (((TensorTimeLastFubini.measurePreserving_split n).symm
      (TensorTimeLastFubini.split n)).quasiMeasurePreserving.ae_eq_comp hk)
  apply TensorTimeLastFubini.product_eq_of_sections
  filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
      (hs := measurableSet_Ioc (a := r.left n) (b := r.right n))
      (hμs := by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      (c := (((v ⊗ₜ[ℝ] h : _ ⊗[ℝ] _)) : OrderedWienerRows.Value G N n)),
    OrderedWienerFirst.cutoff_ae_eq G N (r.left n) (r.right n) (r.site n), hfull]
    with t ht hc hf
  change value G N n (OrderedWienerRows.step G N n r t) =ᵐ[_] _
  change OrderedWienerRows.step G N n r t = _ at ht
  rw [ht]
  filter_upwards [TensorTimeLastFubini.value_tmul_ae_eq S n (prefixRealize G N n) v h,
    hp, hf, Lp.coeFn_zero (E := OrderedWienerTensor.HilbertPower S (n + 1))
      (p := (2 : ℝ≥0∞)) (μ := TensorTimePower.timePi n)] with s hs hp hf hz
  simp only [Function.comp_apply, TensorTimeLastFubini.split_symm_apply] at hf
  have htuple : (fun i : Fin (n + 1) ↦
      OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i)
        ((Fin.snoc s t : Fin (n + 1) → ℝ≥0) i)) =
      Fin.snoc (fun i : Fin n ↦
        OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i) (s i))
        (OrderedWienerFirst.cutoff G N (r.left n) (r.right n) (r.site n) t) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  change _ = k (Fin.snoc s t)
  rw [hf, htuple, ← TensorTimeLastSlot.appendLast_pure, hc]
  by_cases htmem : t ∈ Ioc (r.left n) (r.right n)
  · rw [Set.indicator_of_mem htmem, Set.indicator_of_mem htmem]
    exact hs.trans (congrArg (TensorTimeLastSlot.appendLast S n v) hp)
  · rw [Set.indicator_of_notMem htmem, Set.indicator_of_notMem htmem, map_zero, hz]
    apply (norm_eq_zero.mp _).symm
    rw [TensorTimeLastSlot.norm_appendLast, norm_zero, zero_mul]

/-- Finite original rectangle sums satisfy the same deterministic diagram. -/
theorem product_raw (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    product G N n (OrderedWienerRows.raw G N n c) =
      TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) (n + 1)
        (OrderedWienerCompletion.rawTensor G N (n + 1) c) := by
  change product G N n (∑ r ∈ c.support, c r • OrderedWienerRows.step G N n r) =
    TensorTimePower.realize _ _
      (∑ r ∈ c.support, c r • OrderedWienerCompletion.rectangleTensor G N (n + 1) r)
  simp only [map_sum, map_smul, product_step]

set_option maxHeartbeats 6400000 in
/-- The last-slot Fubini diagram on the entire original chronological completion. -/
theorem product_realize (n : ℕ) (h : OrderedWienerCompletion.Domain G N (n + 1)) :
    product G N n (OrderedWienerRows.realize G N n h) =
      TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) (n + 1)
        (OrderedWienerCompletion.tensor G N (n + 1) h) := by
  refine Completion.induction_on h
    (isClosed_eq ((product G N n).continuous.comp (OrderedWienerRows.realize G N n).continuous)
      ((TensorTimePower.realize _ (n + 1)).continuous.comp
        (OrderedWienerCompletion.tensor G N (n + 1)).continuous)) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  erw [OrderedWienerRows.realize_mk]
  change _ = TensorTimePower.realize _ _ (SimpleIntegralCompletion.integral _ _)
  erw [SimpleIntegralCompletion.integral_mk]
  exact product_raw G N n c

end PAM.OrderedWienerLastFubini
