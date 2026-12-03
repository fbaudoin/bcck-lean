module
public import BCCK.GasketScaledCellFormLimit
public import BCCK.GasketPhysicalZeroTest

/-! # Genuine geometric subdivision of each dyadic cell -/

@[expose] public section
open Function Set
open scoped BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketScaledCellSubdivision
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketMeshWords
open GasketCellGluing GasketDyadicCellPartition GasketPhysicalZeroTest

theorem cellWord_append (u v : List (Fin 3)) (x : Compact) :
    cellWord (u++v) x = cellWord u (cellWord v x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change cell i (cellWord (u++v) x) = cell i (cellWord u (cellWord v x))
    rw [ih]

theorem scaledCell_snoc (m : ℤ) (n : ℕ) (w : Words n) (i : Fin 3) (z : Compact) :
    scaledCell (m-1) (n+1) (Fin.snoc w i) z = scaledCell m n w (cell i z) := by
  rw [scaledCell_eq,scaledCell_eq]
  have hIdx : m-1+((n+1:ℕ):ℤ) = m+(n:ℤ) := by omega
  rw [hIdx]
  have hword : List.ofFn (Fin.snoc w i) = List.ofFn w ++ [i] := by
    rw [Fin.snoc_eq_append,List.ofFn_fin_append,List.ofFn_succ,List.ofFn_zero]
    rfl
  rw [hword,cellWord_append]
  rfl

theorem onCell_snoc (m : ℤ) (n : ℕ) (u : GasketEnergyHilbert.Domain)
    (w : Words n) (i : Fin 3) (z : Compact) :
    GasketScaledCellFormLimit.onCell (m-1) u (n+1) (Fin.snoc w i) z =
      GasketScaledCellFormLimit.onCell m u n w (cell i z) := by
  rw [GasketScaledCellFormLimit.onCell_apply,GasketScaledCellFormLimit.onCell_apply,scaledCell_snoc]

end BCCK.GasketScaledCellSubdivision
