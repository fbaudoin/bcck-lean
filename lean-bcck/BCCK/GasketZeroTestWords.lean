module
public import BCCK.GasketPhysicalZeroTest

/-! # Exact values of a single-cell test on every cell of an expanding copy -/

@[expose] public section
open Function hiding extend
open Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketZeroTestWords
open GasketDilationSpace GasketAddresses GasketMeshWords GasketCellGluing
open GasketSpatialCovers GasketGlobalHarmonicWeight GasketDyadicCellPartition
open GasketPhysicalZeroTest GasketCellZeroTest GasketEnergyZeroExtension

/-- At the chosen depth, every other cell restriction is identically zero. -/
theorem extend_word_value (u w : List (Fin 3)) (hlen : u.length = w.length)
    (v : ZeroCorner) (x : Compact) :
    (extend u v).val (cellWord w x) = if u = w then v.val x else 0 := by
  induction u generalizing w with
  | nil =>
    have hw : w = [] := List.length_eq_zero_iff.mp hlen.symm
    subst w
    simp [extend,cellWord]
  | cons a u ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      change (single a (extend u v)).val (cell b (cellWord w x)) = _
      rw [single_value]
      have hw : u.length = w.length := by simpa only [List.length_cons,Nat.succ.injEq] using hlen
      by_cases hab : a = b
      · subst b
        simp only [List.cons.injEq,true_and,ite_true,ih w hw]
      · simp [hab]

def prependZero (n : ℕ) (w : Words n) : Words (n+1) := Fin.cons 0 w

theorem unitCell_prepend (n : ℕ) (w : Words n) (x : Compact) :
    unitCell (n+1) (prependZero n w) x = unitCell n w x := by
  unfold unitCell
  rw [← GasketHarmonicMeshWeight.inclusion_cellWord,
    ← GasketHarmonicMeshWeight.inclusion_cellWord]
  rw [prependZero,List.ofFn_cons]
  exact step_position n (cellWord (List.ofFn w) x)

theorem base_value (n : ℕ) (u w : Words n) (v : ZeroCorner) (x : Compact) :
    test 0 n u v (unitCell n w x) = if u = w then v.val x else 0 := by
  unfold test unitCell
  rw [Function.comp_apply,zero_add,GasketPathDilation.dilation_neg,
    ← GasketHarmonicMeshWeight.inclusion_cellWord,byZero_inclusion]
  change (extend (List.ofFn u) v).val (cellWord (List.ofFn w) x) = _
  rw [extend_word_value _ _ (by simp)]
  congr 1
  exact propext List.ofFn_inj

end BCCK.GasketZeroTestWords
