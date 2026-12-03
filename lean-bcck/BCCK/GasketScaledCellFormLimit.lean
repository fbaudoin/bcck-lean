module
public import BCCK.GasketCellFormLimit
public import BCCK.GasketCompactPair
public import BCCK.GasketDyadicCellPartition

/-! # Decomposition of the literal form into actual dyadic-cell mixed energies -/

@[expose] public section
open Filter
open scoped Topology ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketScaledCellFormLimit
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketEnergyHilbert
open GasketDyadicCellPartition GasketPhysicalCellEnergy GasketContinuousEnergy GasketCellFormLimit

local notation "E" => GasketInfiniteEnergy.energy
local notation "𝓔" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion
local notation "pair" => GasketWeightedCompact.pair

def onCell (m : ℤ) (u : Domain) (n : ℕ) (w : Words n) : C(Compact,ℝ) :=
  restriction (pull m (profile u)) n w

theorem onCell_apply (m : ℤ) (u : Domain) (n : ℕ) (w : Words n) (z : Compact) :
    onCell m u n w z = profile u (scaledCell m n w z) := rfl

theorem pull_finite (m : ℤ) (u : Domain) : E (pull m (profile u)) < ∞ := by
  change E (profile u ∘ dilation m) < ∞
  rw [GasketInfiniteEnergy.energy_dilation]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (profile_finite u)

theorem onCell_finite (m : ℤ) (u : Domain) (n : ℕ) (w : Words n) :
    formEnergy (onCell m u n w) < ∞ :=
  (cell_finite _ (pull_finite m u) n w).lt_top

theorem onCell_pair (m : ℤ) (u v : Domain) (n : ℕ) (w : Words n) :
    pair (planeVersion (onCell m u n w)) (planeVersion (onCell m v n w)) =
      ((formEnergy (onCell m (u+v) n w)).toReal-
        (formEnergy (onCell m (u-v) n w)).toReal)/4 := by
  unfold GasketWeightedCompact.pair formEnergy
  congr 2
  · apply congrArg ENNReal.toReal
    apply GasketInfiniteEnergy.limit_congr
    intro z hz
    let a : Compact := ⟨z,hz⟩
    simp only [Pi.add_apply]
    rw [show planeVersion (onCell m u n w) z = _ from planeVersion_at _ a,
      show planeVersion (onCell m v n w) z = _ from planeVersion_at _ a,
      show planeVersion (onCell m (u+v) n w) z = _ from planeVersion_at _ a]
    exact (congrFun (GasketRegularDirichletForm.values.map_add u v) (scaledCell m n w a)).symm
  · apply congrArg ENNReal.toReal
    apply GasketInfiniteEnergy.limit_congr
    intro z hz
    let a : Compact := ⟨z,hz⟩
    simp only [Pi.sub_apply]
    rw [show planeVersion (onCell m u n w) z = _ from planeVersion_at _ a,
      show planeVersion (onCell m v n w) z = _ from planeVersion_at _ a,
      show planeVersion (onCell m (u-v) n w) z = _ from planeVersion_at _ a]
    exact (congrFun (GasketRegularDirichletForm.values.map_sub u v) (scaledCell m n w a)).symm

theorem sum_onCell_tendsto (m : ℤ) (u : Domain) :
    Tendsto (fun n : ℕ ↦ ∑ w : Words n,(formEnergy (onCell m u n w)).toReal) atTop
      (𝓝 ((5/3:ℝ)^m*(E (profile u)).toReal)) := by
  have h := sum_cell_tendsto _ (pull_finite m u)
  change Tendsto _ _ (𝓝 (E (profile u ∘ dilation m)).toReal) at h
  rw [GasketInfiniteEnergy.energy_dilation,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

theorem sum_pair_tendsto (m : ℤ) (u v : Domain) :
    Tendsto (fun n : ℕ ↦ ∑ w : Words n,
      pair (planeVersion (onCell m u n w)) (planeVersion (onCell m v n w)))
      atTop (𝓝 ((5/3:ℝ)^m*𝓔 u v)) := by
  have h := ((sum_onCell_tendsto m (u+v)).sub (sum_onCell_tendsto m (u-v))).div_const 4
  rw [show ((5/3:ℝ)^m*(E (profile (u+v))).toReal-(5/3:ℝ)^m*(E (profile (u-v))).toReal)/4 =
      (5/3:ℝ)^m*𝓔 u v by rw [GasketCellFormLimit.polar]; ring] at h
  apply h.congr
  intro n
  simp only [onCell_pair]
  rw [← Finset.sum_div,← Finset.sum_sub_distrib]

end BCCK.GasketScaledCellFormLimit
