module
public import BCCK.GasketScaledCellFormLimit
public import BCCK.GasketZeroTestRefinement
public import BCCK.GasketEnergyDensity

/-! # The original global form localized against one physical-cell test -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCellTestPair
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketEnergyHilbert
open GasketNormalizedMeasure GasketPhysicalZeroTest GasketCellZeroTest
open GasketDyadicCellPartition GasketContinuousEnergy GasketZeroTestRefinement GasketZeroTestWords
open GasketScaledCellFormLimit GasketGlobalHarmonicWeight GasketCellFormLimit

local notation "E" => GasketInfiniteEnergy.energy
local notation "𝓔" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion
local notation "pair" => GasketWeightedCompact.pair

theorem test_memLp (m : ℤ) (n : ℕ) (w : Words n) (v : ZeroCorner) :
    MemLp (test m n w v) 2 normalized := by
  let : IsFiniteMeasureOnCompacts normalized := GasketEnergyDensity.finiteOnCompacts
  exact (continuous_test m n w v).memLp_of_hasCompactSupport (compactSupport_test m n w v)

theorem test_finite (m : ℤ) (n : ℕ) (w : Words n)
    (v : ZeroCorner) (hv : formEnergy v.val < ∞) :
    E (test m n w v) < ∞ := by
  rw [energy_test]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv

def lift (m : ℤ) (n : ℕ) (w : Words n)
    (v : ZeroCorner) (hv : formEnergy v.val < ∞) : Domain :=
  let h := test_memLp m n w v
  ⟨h.toLp _,⟨_,h,continuous_test m n w v,test_finite m n w v hv,rfl⟩⟩

theorem profile_lift (m : ℤ) (n : ℕ) (w : Words n)
    (v : ZeroCorner) (hv : formEnergy v.val < ∞) (x : Space) :
    profile (lift m n w v hv) x = test m n w v x :=
  congrFun (GasketRegularDirichletForm.values_of_representative _
    (continuous_test m n w v) (test_memLp m n w v) (test_finite m n w v hv)) x

theorem pull_test (m : ℤ) (n : ℕ) (w : Words n) (v : ZeroCorner) (x : Space) :
    test m n w v (dilation m x) = test 0 n w v x := by
  unfold test
  rw [Function.comp_apply,Function.comp_apply,GasketInfiniteEnergy.dilation_add,zero_add]
  rw [show m + -(m + (n:ℤ)) = -(n:ℤ) by omega]

theorem form_lift (m : ℤ) (n : ℕ) (w : Words n)
    (v : ZeroCorner) (hv : formEnergy v.val < ∞) (u : Domain) :
    (5/3:ℝ)^m*𝓔 u (lift m n w v hv) =
      pair (planeVersion (onCell m u n w)) (planeVersion v.val) := by
  classical
  let q := lift m n w v hv
  apply tendsto_nhds_unique (GasketScaledCellFormLimit.sum_pair_tendsto m u q)
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.mpr ⟨n,fun N hN ↦ ?_⟩
  obtain ⟨b,hb,hbTest⟩ := exists_refine n N hN w v
  have hright (a : Words N) (z : Compact) :
      onCell m q N a z = if b = a then v.val z else 0 := by
    rw [onCell_apply,profile_lift]
    change test m n w v (dilation m (unitCell N a z)) = _
    rw [pull_test,← hbTest,base_value]
  symm
  change (∑ a : Words N, pair (planeVersion (onCell m u N a))
    (planeVersion (onCell m q N a))) = _
  rw [Finset.sum_eq_single b]
  · apply GasketCompactPair.pair_congr
    · intro x hx
      let z : Compact := ⟨x,hx⟩
      change planeVersion (onCell m u N b) z.val = planeVersion (onCell m u n w) z.val
      rw [planeVersion_at,planeVersion_at,onCell_apply,onCell_apply]
      change profile u (dilation m (unitCell N b z)) = profile u (dilation m (unitCell n w z))
      rw [hb]
    · intro x hx
      let z : Compact := ⟨x,hx⟩
      change planeVersion (onCell m q N b) z.val = planeVersion v.val z.val
      rw [planeVersion_at,planeVersion_at,hright,ite_eq_left rfl]
  · intro a _ ha
    rw [← GasketCompactPair.zero_right (planeVersion (onCell m u N a))]
    apply GasketCompactPair.pair_congr _ _ _ _ (fun _ _ ↦ rfl)
    intro x hx
    let z : Compact := ⟨x,hx⟩
    change planeVersion (onCell m q N a) z.val = 0
    rw [planeVersion_at,hright,ite_eq_right ha.symm]
  · simp

end BCCK.GasketCellTestPair
