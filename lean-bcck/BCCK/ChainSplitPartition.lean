module
public import BCCK.FundamentalChainSplit
public import BCCK.WhiteTensorAveraging
public import Mathlib.Order.Interval.Finset.Fin
/-! # A strict deterministic split partitions the original ordered tapes

Away from the deterministic time boundary, every chronological tape has exactly
one before/after prefix length. Summing the corresponding cutoff coefficients
recovers the original coefficient, also after the literal 1/N! permutation
average. Original positive-time/spatial product tuples avoid the boundary almost
everywhere, including the zero-slot case. No stochastic product law is used.
-/
@[expose] public section
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace BCCK.ChainSplitPartition

/-- The original strict before/after split for the prescribed prefix length. -/
def slotWindow {N : ℕ} (a : ℝ) (k : Fin (N+1)) (s : Fin N → ℝ) : Prop :=
  ∀ i, (i.val < k.val → s i < a) ∧ (k.val ≤ i.val → a < s i)

/-- A strictly ordered tape avoiding the boundary has a valid strict prefix split. -/
theorem exists_slotWindow {N : ℕ} (s : Fin N → ℝ) (hs : StrictMono s)
    (a : ℝ) (ha : ∀ i, s i ≠ a) : ∃ k : Fin (N+1), slotWindow a k s := by
  classical
  let E := Finset.univ.filter (fun i ↦ s i < a)
  have hEN : E.card ≤ N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (fun i ↦ s i < a) Finset.univ)
  let k : Fin (N+1) := ⟨E.card, Nat.lt_succ_of_le hEN⟩
  refine ⟨k, fun i ↦ ?_⟩
  have hLeft (hi : s i < a) : i.val < k.val := by
    have hSub : Finset.Iic i ⊆ E := by
      intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hs.monotone (Finset.mem_Iic.mp hj)).trans_lt hi⟩
    have hc := Finset.card_le_card hSub
    exact Nat.lt_of_succ_le (by simpa only [Fin.card_Iic] using hc)
  have hRight (hi : a < s i) : k.val ≤ i.val := by
    have hSub : E ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      exact hs.lt_iff_lt.mp ((Finset.mem_filter.mp hj).2.trans hi)
    have hc := Finset.card_le_card hSub
    simpa only [Fin.card_Iio] using hc
  constructor
  · intro hik
    by_contra hia
    have hai : a < s i := lt_of_le_of_ne (le_of_not_gt hia) (Ne.symm (ha i))
    exact (not_lt_of_ge (hRight hai)) hik
  · intro hki
    by_contra hai
    have hia : s i < a := lt_of_le_of_ne (le_of_not_gt hai) (ha i)
    exact (not_lt_of_ge hki) (hLeft hia)

/-- Two strict prefix splits of the same tape must have equal lengths. -/
theorem slotWindow_unique {N : ℕ} (s : Fin N → ℝ) (a : ℝ)
    (k l : Fin (N+1)) (hk : slotWindow a k s) (hl : slotWindow a l s) : k = l := by
  apply Fin.ext
  by_contra hne
  wlog hlt : k.val < l.val generalizing k l
  · exact this l k hl hk (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let i : Fin N := ⟨k.val,lt_of_lt_of_le hlt (Nat.le_of_lt_succ l.isLt)⟩
  exact (not_lt_of_ge (le_of_lt ((hl i).1 hlt))) ((hk i).2 le_rfl)

variable {X : Type*}

/-- The original ordered coefficient with its strict prescribed prefix window. -/
def windowedOrdered {N : ℕ} (p : ℝ → X → X → ℝ) (β a T : ℝ) (x y : X)
    (k : Fin (N+1)) (w : Fin N → ℝ × X) : ℝ := by
  classical
  exact if slotWindow a k (fun i ↦ (w i).1) then
    FundamentalKernel.ordered p β T x y w else 0

/-- The strict cutoff coefficients partition the literal original ordered coefficient. -/
theorem ordered_sum_windowed {N : ℕ} (p : ℝ → X → X → ℝ) (β a T : ℝ) (x y : X)
    (w : Fin N → ℝ × X) (hb : ∀ i, (w i).1 ≠ a) :
    FundamentalKernel.ordered p β T x y w = ∑ k : Fin (N+1),
      windowedOrdered p β a T x y k w := by
  classical
  by_cases hc : HeatChaosKernel.chronological (fun i ↦ (w i).1) T
  · obtain ⟨k,hk⟩ := exists_slotWindow (fun i ↦ (w i).1) hc.1 a hb
    rw [Finset.sum_eq_single k]
    · simp [windowedOrdered,hk]
    · intro l _ hl
      have hn : ¬ slotWindow a l (fun i ↦ (w i).1) :=
        fun h ↦ hl (slotWindow_unique _ _ _ _ h hk)
      simp [windowedOrdered,hn]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  · have hz : FundamentalKernel.ordered p β T x y w = 0 := by
      simp [FundamentalKernel.ordered,hc]
    simp [windowedOrdered,hz]

/-- The partition commutes with the actual finite factorial-normalized slot average. -/
theorem average_sum_windowed {N : ℕ} (p : ℝ → X → X → ℝ) (β a T : ℝ) (x y : X)
    (w : Fin N → ℝ × X) (hb : ∀ i, (w i).1 ≠ a) :
    WhiteTensorAveraging.scalarAverage N (FundamentalKernel.ordered p β T x y) w =
      ∑ k : Fin (N+1), WhiteTensorAveraging.scalarAverage N
        (windowedOrdered p β a T x y k) w := by
  classical
  unfold WhiteTensorAveraging.scalarAverage
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  exact ordered_sum_windowed p β a T x y (w ∘ q) (fun i ↦ hb (q i))

variable [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Original white tuples avoid a deterministic split time almost everywhere. -/
theorem ae_avoid_split (N : ℕ) (a : ℝ) :
    ∀ᵐ w ∂WhiteHeatChainMeasure.tuple μ N, ∀ i : Fin N, (w i).1 ≠ a := by
  apply ae_all_iff.mpr
  intro i
  let : NullSingletonClass TemporalNoise.timeMeasure := by
    unfold TemporalNoise.timeMeasure
    infer_instance
  have hbase : ∀ᵐ q : ℝ × X ∂WhiteHeatChainMeasure.base μ, q.1 ≠ a :=
    (Measure.quasiMeasurePreserving_fst (μ := TemporalNoise.timeMeasure) (ν := μ)).ae
      (Measure.ae_ne TemporalNoise.timeMeasure a)
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin N ↦ WhiteHeatChainMeasure.base μ) i).ae hbase

/-- The partition holds in the original physical white tuple measure. -/
theorem average_sum_windowed_ae (N : ℕ) (p : ℝ → X → X → ℝ)
    (β a T : ℝ) (x y : X) :
    WhiteTensorAveraging.scalarAverage N (FundamentalKernel.ordered p β T x y) =ᵐ[
      WhiteHeatChainMeasure.tuple μ N] fun w ↦ ∑ k : Fin (N+1),
        WhiteTensorAveraging.scalarAverage N (windowedOrdered p β a T x y k) w :=
  (ae_avoid_split μ N a).mono (fun w hw ↦ average_sum_windowed p β a T x y w hw)
end BCCK.ChainSplitPartition
