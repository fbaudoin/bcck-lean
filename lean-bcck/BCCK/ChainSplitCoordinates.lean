module
public import BCCK.ChainSplitPartition
/-! # The actual prefix and local suffix of each original white tuple

Extracting the prefix and subtracting the deterministic split time from the
suffix gives literal local tapes whose packed concatenation is the original
tuple. Their two strict chronologies are equivalent to the original chronology
and its prescribed prefix window. Thus the genuine shared-point heat integral
is exactly the cutoff coefficient used in the finite partition.
-/
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.ChainSplitCoordinates
variable {X : Type*}

/-- The original early slots, with their original times. -/
def early {n m : ℕ} (w : Fin (n+m) → ℝ × X) (i : Fin n) : ℝ × X := w (i.castAdd m)
/-- The original late slots, expressed in the local late time origin. -/
def late {n m : ℕ} (a : ℝ) (w : Fin (n+m) → ℝ × X) (j : Fin m) : ℝ × X :=
  ((w (j.natAdd n)).1-a,(w (j.natAdd n)).2)

/-- Packing the actual local pieces recovers the exact original tuple. -/
theorem packed_early_late {n m : ℕ} (a : ℝ) (w : Fin (n+m) → ℝ × X) :
    FundamentalChainSplit.packed a (early w) m (late a w) = w := by
  rw [FundamentalChainSplit.packed_eq_append]
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [early]
  · simp [late]

/-- The strict local window predicates retain exactly the original global split. -/
theorem local_chronology_iff {n m : ℕ} (a T : ℝ) (ha : 0 < a) (haT : a < T)
    (w : Fin (n+m) → ℝ × X) :
    (HeatChaosKernel.chronological (fun i ↦ (early w i).1) a ∧
      HeatChaosKernel.chronological (fun j ↦ (late a w j).1) (T-a)) ↔
    (HeatChaosKernel.chronological (fun i ↦ (w i).1) T ∧
      ChainSplitPartition.slotWindow a (⟨n,by omega⟩ : Fin (n+m+1)) (fun i ↦ (w i).1)) := by
  constructor
  · rintro ⟨hE,hL⟩
    refine ⟨?_,?_⟩
    · have hc := FundamentalChainSplit.chronological_packed a T ha haT
        (early w) (late a w) hE hL
      rwa [packed_early_late] at hc
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · constructor
        · intro _
          exact (hE.2 j).2
        · intro hj
          exact False.elim (Nat.not_le_of_lt j.isLt hj)
      · constructor
        · intro hj
          exact False.elim (by have := j.isLt; simp only [Fin.val_natAdd] at hj; omega)
        · intro _
          have hh := (hL.2 j).1
          change 0 < (w (j.natAdd n)).1-a at hh
          linarith
  · rintro ⟨hc,hw⟩
    constructor
    · refine ⟨fun i j hij ↦ hc.1 (show i.castAdd m < j.castAdd m from hij),fun i ↦ ?_⟩
      exact ⟨(hc.2 (i.castAdd m)).1,(hw (i.castAdd m)).1 i.isLt⟩
    · refine ⟨fun i j hij ↦ sub_lt_sub_right
        (hc.1 ((Fin.natAdd_lt_natAdd_iff n).mpr hij)) a,fun j ↦ ?_⟩
      have hLower := (hw (j.natAdd n)).2 (by simp)
      have hUpper := (hc.2 (j.natAdd n)).2
      change 0 < (w (j.natAdd n)).1-a ∧ (w (j.natAdd n)).1-a < T-a
      exact ⟨sub_pos.mpr hLower,sub_lt_sub_right hUpper a⟩

variable [MeasurableSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)

include hCK in
/-- The actual common spatial integral is the literal global cutoff coefficient. -/
theorem integral_windowed {n m : ℕ} (β a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (w : Fin (n+m) → ℝ × X) :
    Integrable (fun z ↦ FundamentalKernel.ordered p β (T-a) x z (late a w) *
      FundamentalKernel.ordered p β a z y (early w)) μ ∧
      (∫ z, FundamentalKernel.ordered p β (T-a) x z (late a w) *
        FundamentalKernel.ordered p β a z y (early w) ∂μ) =
        ChainSplitPartition.windowedOrdered p β a T x y
          (⟨n,by omega⟩ : Fin (n+m+1)) w := by
  have h := FundamentalChainSplit.integral_split_cutoff μ p hCK β a T ha haT x y
    (early w) (late a w)
  have he : FundamentalChainSplit.splitOrdered p β a T x y (early w) (late a w) =
      ChainSplitPartition.windowedOrdered p β a T x y (⟨n,by omega⟩ : Fin (n+m+1)) w := by
    classical
    unfold FundamentalChainSplit.splitOrdered ChainSplitPartition.windowedOrdered
    simp only [local_chronology_iff a T ha haT w, packed_early_late]
    by_cases hc : HeatChaosKernel.chronological (fun i ↦ (w i).1) T
    · simp only [hc,true_and]
    · simp [hc,FundamentalKernel.ordered]
  exact ⟨h.1,h.2.trans he⟩
end BCCK.ChainSplitCoordinates
