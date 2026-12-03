module
public import BCCK.WhiteEndpointBlockTensor
public import BCCK.ChainSplitSum

/-! # Actual finite white tensor partition across each deterministic split -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 850000
namespace BCCK.WhiteSplitCutTensor
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (β r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
local notation "V" => WhiteNoiseSpace.Space μ
local notation "O" => FundamentalWhiteTensor.orderedTensor μ p β heat r C hr hr1 hC hu
local notation "W" => WhiteHeatTensor.equivalence μ
local notation "M" => WhiteHeatChainMeasure.tuple μ

/-- The true before/after prefix window is measurable on the original time-space tuple. -/
theorem measurableSet_slotWindow {N : ℕ} (a : ℝ) (k : Fin (N+1)) :
    MeasurableSet {w : Fin N → ℝ × X | ChainSplitPartition.slotWindow a k (fun i ↦ (w i).1)} := by
  classical
  unfold ChainSplitPartition.slotWindow
  simp only [Set.ofPred_forall,Set.ofPred_and]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter (fun _ : i.val < k.val ↦
      measurableSet_lt ((measurable_pi_apply i).fst) measurable_const)
  · exact MeasurableSet.iInter (fun _ : k.val ≤ i.val ↦
      measurableSet_lt measurable_const ((measurable_pi_apply i).fst))

include heat hr hr1 hC hu in
/-- Every cut is an actual L² restricted original ordered heat tape, for all degrees. -/
theorem memLp_cut {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) (k : Fin (N+1)) :
    MemLp (ChainSplitPartition.windowedOrdered p β a T x y k) 2 (M N) := by
  have h := FundamentalWhiteTensor.memLp_ordered μ p β heat r C hr hr1 hC hu N T hT x y
  exact h.indicator (measurableSet_slotWindow (X := X) a k).nullMeasurableSet

/-- The actual white Hilbert tensor with the prescribed strict split window. -/
def cut {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) (k : Fin (N+1)) : HilbertPower V N :=
  WhiteHeatTensor.ofMemLp μ N (ChainSplitPartition.windowedOrdered p β a T x y k)
    (memLp_cut μ p heat β r C hr hr1 hC hu a T hT x y k)
local notation "B" => cut μ p heat β r C hr hr1 hC hu

theorem cut_ae {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) (k : Fin (N+1)) :
    W N (B a T hT x y k) =ᵐ[M N] ChainSplitPartition.windowedOrdered p β a T x y k :=
  WhiteHeatTensor.ofMemLp_ae μ N _ _

/-- The finite sum of all true cut tensors is exactly the original ordered coefficient. -/
theorem sum_cut {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) :
    (∑ k : Fin (N+1), B a T hT x y k) = O N T hT x y := by
  apply (W N).injective
  rw [map_sum]
  apply Lp.ext
  have hs : ∀ᵐ w ∂M N, ∀ k : Fin (N+1),
      W N (B a T hT x y k) w = ChainSplitPartition.windowedOrdered p β a T x y k w :=
    ae_all_iff.mpr (fun k ↦ cut_ae μ p heat β r C hr hr1 hC hu a T hT x y k)
  filter_upwards [hs,Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin (N+1) ↦ W N (B a T hT x y k)),
    WhiteEndpointBlockTensor.ordered_ae μ p heat β r C hr hr1 hC hu N T hT x y,
    ChainSplitPartition.ae_avoid_split μ N a] with w hw hsum ho ht
  exact hsum.trans ((Finset.sum_congr rfl (fun k _ ↦ hw k)).trans
    ((ChainSplitPartition.ordered_sum_windowed p β a T x y w ht).symm.trans ho.symm))
end BCCK.WhiteSplitCutTensor
