module
public import BCCK.GasketCellZeroTest
public import BCCK.GasketDyadicCellPartition

/-! # Extension by zero on a genuine dyadic cell of the original gasket -/

@[expose] public section
open Set Function MeasureTheory
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketPhysicalZeroTest
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketMeshWords
open GasketGlobalHarmonicWeight GasketHarmonicMeshWeight GasketDyadicCellPartition
open GasketEnergyZeroExtension GasketCellZeroTest GasketContinuousEnergy GasketPathDilation

local notation "E" => GasketInfiniteEnergy.energy
local notation "ι" => GasketInfinitePaths.inclusion

def compactTest {n : ℕ} (w : Words n) (v : ZeroCorner) : BoundaryZero :=
  ⟨(extend (List.ofFn w) v).val, (extend (List.ofFn w) v).property 1,
    (extend (List.ofFn w) v).property 2⟩

def test (m : ℤ) (n : ℕ) (w : Words n) (v : ZeroCorner) : Space → ℝ :=
  byZero (compactTest w v) ∘ dilation (-(m+(n:ℤ)))

theorem scaledCell_eq (m : ℤ) (n : ℕ) (w : Words n) (z : Compact) :
    scaledCell m n w z = dilation (m+(n:ℤ)) (ι (cellWord (List.ofFn w) z)) := by
  unfold scaledCell unitCell
  rw [← inclusion_cellWord, GasketInfiniteEnergy.dilation_add,add_comm]

theorem test_on_cell (m : ℤ) (n : ℕ) (w : Words n) (v : ZeroCorner) (z : Compact) :
    test m n w v (scaledCell m n w z) = v.val z := by
  rw [scaledCell_eq,test,Function.comp_apply,dilation_neg,byZero_inclusion]
  exact extend_value (List.ofFn w) v z

theorem test_off_cell (m : ℤ) (n : ℕ) (w : Words n) (v : ZeroCorner)
    (x : Space) (hx : x ∉ scaledCellSet m n w) : test m n w v x = 0 := by
  let k := m+(n:ℤ)
  change byZero (compactTest w v) (dilation (-k) x) = 0
  by_cases h : dilation (-k) x ∈ range ι
  · obtain ⟨y,hy⟩ := h
    rw [← hy,byZero_inclusion]
    apply GasketCellZeroTest.extend_zero
    rintro ⟨z,rfl⟩
    apply hx
    refine ⟨z,?_⟩
    rw [scaledCell_eq,hy]
    simpa only [neg_neg] using dilation_neg (-k) x
  · exact byZero_outside _ _ h

theorem continuous_test (m : ℤ) (n : ℕ) (w : Words n) (v : ZeroCorner) :
    Continuous (test m n w v) :=
  (continuous_byZero _).comp (continuous_dilation _)

theorem compactSupport_test (m : ℤ) (n : ℕ) (w : Words n) (v : ZeroCorner) :
    HasCompactSupport (test m n w v) := by
  have hc : Continuous (scaledCell m n w) :=
    (continuous_dilation _).comp (continuous_unitCell n w)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_range hc)
  intro x hx
  by_contra hn
  exact hx (test_off_cell m n w v x hn)

theorem energy_test (m : ℤ) (n : ℕ) (w : Words n) (v : ZeroCorner) :
    E (test m n w v) = ENNReal.ofReal ((5/3:ℝ)^(-m))*formEnergy v.val := by
  unfold test
  rw [GasketInfiniteEnergy.energy_dilation,energy_byZero]
  change _ * formEnergy (extend (List.ofFn w) v).val = _
  rw [extend_energy,List.length_ofFn,← mul_assoc,← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 5/3),
    ← ENNReal.ofReal_mul (by positivity),← zpow_natCast,
    ← zpow_add₀ (by norm_num : (5/3:ℝ) ≠ 0)]
  congr 3
  omega

end BCCK.GasketPhysicalZeroTest
