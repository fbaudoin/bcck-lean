module
public import BCCK.GasketZeroTestWords

/-! # A test's physical cell and pointwise values stay fixed in larger expanding copies -/

@[expose] public section
open Set
open scoped BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketZeroTestRefinement
open GasketDilationSpace GasketAddresses GasketSpatialCovers
open GasketGlobalHarmonicWeight GasketDyadicCellPartition
open GasketPhysicalZeroTest GasketCellZeroTest GasketZeroTestWords

theorem scale_zero_unit (n : ℕ) (w : Words n) (z : Compact) :
    scaledCell 0 n w z = unitCell n w z := by
  unfold scaledCell
  apply Subtype.ext
  change (2:ℝ)^(0:ℤ) • (unitCell n w z).val = _
  simp

theorem test_prepend (n : ℕ) (w : Words n) (v : ZeroCorner) :
    test 0 (n+1) (prependZero n w) v = test 0 n w v := by
  have he (z : Compact) :
      scaledCell 0 (n+1) (prependZero n w) z = scaledCell 0 n w z := by
    simp only [scale_zero_unit,unitCell_prepend]
  funext x
  by_cases hx : x ∈ scaledCellSet 0 n w
  · obtain ⟨z,rfl⟩ := hx
    conv_lhs => rw [← he z]
    rw [test_on_cell,test_on_cell]
  · rw [test_off_cell _ _ _ _ _ hx,test_off_cell]
    rintro ⟨z,hz⟩
    exact hx ⟨z,(he z).symm.trans hz⟩

theorem exists_refine (n N : ℕ) (h : n ≤ N) (w : Words n) (v : ZeroCorner) :
    ∃ b : Words N, (∀ z, unitCell N b z = unitCell n w z) ∧
      test 0 N b v = test 0 n w v := by
  induction h with
  | refl => exact ⟨w,fun _ ↦ rfl,rfl⟩
  | @step k h ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨prependZero k b,fun z ↦ ?_,?_⟩
    · exact (unitCell_prepend k b z).trans (hb z)
    · exact (test_prepend k b v).trans he

end BCCK.GasketZeroTestRefinement
