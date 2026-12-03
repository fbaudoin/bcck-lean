module

public import PAM.TensorTimeChronological
public import PAM.OrderedWienerCausal
public import PAM.TensorTimePast

/-!
# Actual ordered-completion membership of the literal heat kernels

The lift is constructed from deterministic chronological support and symmetric
rectangle density. It is not defined from a stochastic preimage or a Picard term.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PAM.PicardLiteralChronological
variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The pointwise spatial heat-chain sum vanishes outside strict chronology. -/
theorem value_eq_zero_of_not_strictMono (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (s : Fin n → ℝ≥0) (hs : ¬ StrictMono s) :
    PicardLiteralSum.value G N β f n t x s = 0 := by
  unfold PicardLiteralSum.value
  have hterm : ∀ y : Fin n → V, PicardLiteralSpatial.term G N β f n t x y s = 0 := by
    intro y
    have hn : s ∉ PicardLiteralKernel.simplex n t := fun h ↦ hs h.2
    simp only [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
      Set.indicator_of_notMem hn, zero_smul]
  simp only [hterm, tsum_zero]

/-- The actual ordered literal tensor has genuine chronological support, proved
from its original physical spatial series and finite diagonal convergence. -/
theorem ordered_supported (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (PicardLiteralTensor.ordered G N β f n t x) ∈
        TensorTimeChronological.supported (PicardLiteralSpatial.Spatial G N) n := by
  apply (TensorTimeChronological.mem_supported_iff _ _ _).mpr
  filter_upwards [PicardLiteralTensor.realize_ordered_ae_eq G N β L hL hd f n t x]
    with s hs hnot
  exact hs.trans (value_eq_zero_of_not_strictMono G N β f n t x s hnot)

/-- Literal scalar order zero is the heat mean in the original tensor convention. -/
theorem ordered_zero (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x : V) :
    PicardLiteralTensor.ordered G N β f 0 t x =
      OrderedWienerFull.embedScalar (OrderedWienerFirst.Domain G N)
        (G.boundedHeatOperator t f x).re := by
  apply (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) 0).injective
  apply Lp.ext
  have hc : PicardLiteralSum.kernel G N β f 0 t x =
      PicardLiteralLp.coordinateKernel G N β f 0 t x (fun i ↦ Fin.elim0 i) := by
    unfold PicardLiteralSum.kernel
    apply tsum_eq_single (fun i ↦ Fin.elim0 i)
    intro y hy
    exact False.elim (hy (Subsingleton.elim _ _))
  rw [PicardLiteralTensor.realize_ordered, hc]
  filter_upwards [PicardLiteralLp.coordinateKernel_ae_eq G N β f 0 t x
      (fun i ↦ Fin.elim0 i),
    TensorTimePower.realize_zero_ae_eq (PicardLiteralSpatial.Spatial G N)
      (OrderedWienerFull.embedScalar (OrderedWienerFirst.Domain G N)
        (G.boundedHeatOperator t f x).re)] with s hs hz
  refine hs.trans (Eq.trans ?_ hz.symm)
  have hm : s ∈ PicardLiteralKernel.simplex 0 t :=
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
    Set.indicator_of_mem hm]
  let H := PicardLiteralSpatial.Spatial G N
  let L : OrderedWienerTensor.Power H 0 →ₗᵢ[ℝ] OrderedWienerTensor.HilbertPower H 0 :=
    Completion.toComplₗᵢ
  let z : OrderedWienerTensor.Power H 0 := ULift.up 1
  let c : ℝ := (G.boundedHeatOperator t f x).re
  have he : c • z = (ULift.up c : OrderedWienerTensor.Power H 0) := by
    apply ULift.ext
    change c * 1 = c
    exact mul_one c
  exact (L.map_smul c z).symm.trans (congrArg L he)

/-- The original scalar past kernel has exactly its scalar deterministic tensor. -/
theorem tensor_zeroKernel (y : V) (c : ℝ) :
    OrderedWienerCompletion.tensor G N 0 (OrderedWienerCausal.zeroKernel G N y c) =
      OrderedWienerFull.embedScalar (OrderedWienerFirst.Domain G N) c := by
  rw [OrderedWienerCausal.zeroKernel, map_smul, OrderedWienerRows.tensor_prefix]
  change c • OrderedWienerTensor.pureHilbert (OrderedWienerFirst.Domain G N)
    (fun i : Fin 0 ↦ OrderedWienerFirst.cutoff G N _ _ _) = _
  let H := OrderedWienerFirst.Domain G N
  let L : OrderedWienerTensor.Power H 0 →ₗᵢ[ℝ] OrderedWienerTensor.HilbertPower H 0 :=
    Completion.toComplₗᵢ
  let z : OrderedWienerTensor.Power H 0 := ULift.up 1
  have he : c • z = (ULift.up c : OrderedWienerTensor.Power H 0) := by
    apply ULift.ext
    change c * 1 = c
    exact mul_one c
  exact (L.map_smul c z).symm.trans (congrArg L he)

/-- Every literal ordered heat tensor has an actual chronological-completion
preimage, including order zero, without a stochastic identification premise. -/
theorem exists_completed (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    ∃ k : OrderedWienerCompletion.Domain G N n,
      OrderedWienerCompletion.tensor G N n k = PicardLiteralTensor.ordered G N β f n t x := by
  cases n with
  | zero =>
    refine ⟨OrderedWienerCausal.zeroKernel G N x (G.boundedHeatOperator t f x).re, ?_⟩
    rw [tensor_zeroKernel, ordered_zero]
  | succ n =>
    exact TensorTimeChronological.exists_completed G N (Nat.succ_pos n) _
      (ordered_supported G N β L hL hd f (n + 1) t x)

/-- The independently deterministic completed ordered heat kernel. -/
def completed (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) : OrderedWienerCompletion.Domain G N n :=
  Classical.choose (exists_completed G N β L hL hd f n t x)

/-- The completed heat kernel retains the original unsymmetrized literal tensor. -/
theorem tensor_completed (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    OrderedWienerCompletion.tensor G N n (completed G N β L hL hd f n t x) =
      PicardLiteralTensor.ordered G N β f n t x :=
  Classical.choose_spec (exists_completed G N β L hL hd f n t x)

/-- Symmetrizing the actual chronological lift gives exactly the existing literal
symmetric tensor, with the unchanged single inverse factorial. -/
theorem symmetricTensor_completed (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    OrderedWienerIntegral.symmetricTensor G N n (completed G N β L hL hd f n t x) =
      PicardLiteralTensor.symmetric G N β f n t x := by
  apply Subtype.ext
  change OrderedWienerIntegral.tensor G N n _ = _
  rw [TensorTimeChronological.completed_average, tensor_completed]
  rfl

/-- Literal heat-chain sections belong to the actual deterministic past at their
terminal time. Chronology, spatial convergence and finite-horizon support are proved. -/
theorem completed_mem_past (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    completed G N β L hL hd f n t x ∈ OrderedWienerCausal.Past G N n t := by
  apply TensorTimePast.mem_past_of_supported G N n t
  have hrep := PicardLiteralTensor.realize_ordered_ae_eq G N β L hL hd f n t x
  filter_upwards [hrep] with s hs hnot
  change TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
    (OrderedWienerCompletion.tensor G N n (completed G N β L hL hd f n t x)) s = 0
  rw [tensor_completed]
  refine hs.trans ?_
  have hn : s ∉ PicardLiteralKernel.simplex n t := by
    intro h
    exact hnot (fun i ↦ (h.1 i).2.le)
  unfold PicardLiteralSum.value
  have hz : ∀ y : Fin n → V, PicardLiteralSpatial.term G N β f n t x y s = 0 := by
    intro y
    simp only [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
      Set.indicator_of_notMem hn, zero_smul]
  simp only [hz, tsum_zero]

end PAM.PicardLiteralChronological
