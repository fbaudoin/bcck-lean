module
public import BCCK.GasketPhysicalCellEnergy
public import BCCK.GasketWeightedCompact
public import BCCK.GasketHeatEvaluation

/-! # The actual gasket bilinear form is the limit of physical cell polarizations -/

@[expose] public section
open Filter
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCellFormLimit
open GasketDilationSpace GasketEnergyHilbert GasketRegularDirichletForm
open GasketAddresses GasketSpatialCovers GasketPhysicalCellEnergy GasketContinuousEnergy

local notation "E" => GasketInfiniteEnergy.energy
local notation "𝓔" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion

/-- The original continuous representative, as an element of the continuous function space. -/
def profile (u : Domain) : C(Space,ℝ) :=
  ⟨values u,(GasketInfiniteEnergyDomain.representative_spec (toSubmodule u)).choose_spec.1⟩

theorem profile_finite (u : Domain) : E (profile u) < ∞ :=
  (GasketInfiniteEnergyDomain.representative_spec (toSubmodule u)).choose_spec.2.1

theorem profile_memLp (u : Domain) : MeasureTheory.MemLp (profile u) 2
    GasketNormalizedMeasure.normalized :=
  GasketInfiniteEnergyDomain.representative_spec (toSubmodule u) |>.choose

theorem sum_cell_tendsto (f : C(Space,ℝ)) (hf : E f < ∞) :
    Tendsto (fun n : ℕ ↦ ∑ v : Words n, (formEnergy (restriction f n v)).toReal)
      atTop (𝓝 ((E f).toReal)) := by
  classical
  have hm : Monotone (fun n : ℕ ↦ GasketInfiniteEnergy.onCopy f (n:ℤ)) :=
    fun _ _ h ↦ GasketInfiniteEnergy.onCopy_monotone f (Int.ofNat_le.mpr h)
  have hs := tendsto_atTop_iSup hm
  rw [← GasketInfiniteEnergy.energy_eq_nat] at hs
  have ht := (ENNReal.tendsto_toReal hf.ne).comp hs
  apply ht.congr
  intro n
  change (GasketInfiniteEnergy.onCopy f (n:ℤ)).toReal = _
  rw [onCopy_eq_sum,ENNReal.toReal_sum]
  intro v hv
  have hc : formEnergy (restriction f n v) ≤ E f :=
    (Finset.single_le_sum (fun _ _ ↦ zero_le) hv).trans
      (onCopy_eq_sum f n ▸ le_iSup (GasketInfiniteEnergy.onCopy f) (n:ℤ))
  exact (hc.trans_lt hf).ne

theorem cell_finite (f : C(Space,ℝ)) (hf : E f < ∞) (n : ℕ) (v : Words n) :
    formEnergy (restriction f n v) ≠ ∞ := by
  classical
  have hc : formEnergy (restriction f n v) ≤ ∑ w : Words n, formEnergy (restriction f n w) :=
    Finset.single_le_sum (f := fun w : Words n ↦ formEnergy (restriction f n w)) (fun _ _ ↦ zero_le) (Finset.mem_univ v)
  rw [← onCopy_eq_sum] at hc
  exact ((hc.trans (le_iSup (GasketInfiniteEnergy.onCopy f) (n:ℤ))).trans_lt hf).ne

theorem polar (u v : Domain) :
    𝓔 u v = ((E (profile (u+v))).toReal - (E (profile (u-v))).toReal)/4 := by
  change 𝓔 u v = ((E (values (u+v))).toReal - (E (values (u-v))).toReal)/4
  rw [← GasketRegularDirichletForm.diagonal,← GasketRegularDirichletForm.diagonal]
  simp only [ClosedFormAssociation.energy, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  rw [real_inner_comm v u,real_inner_comm (GasketEnergyHilbert.inclusion v)
    (GasketEnergyHilbert.inclusion u)]
  ring

theorem cell_pair_eq (u v : Domain) (n : ℕ) (w : Words n) :
    GasketWeightedCompact.pair (planeVersion (restriction (profile u) n w))
        (planeVersion (restriction (profile v) n w)) =
      ((formEnergy (restriction (profile (u+v)) n w)).toReal -
        (formEnergy (restriction (profile (u-v)) n w)).toReal)/4 := by
  have hp := fun t : Compact ↦ congrFun (values.map_add u v)
    (GasketGlobalHarmonicWeight.unitCell n w t)
  have hm := fun t : Compact ↦ congrFun (values.map_sub u v)
    (GasketGlobalHarmonicWeight.unitCell n w t)
  unfold GasketWeightedCompact.pair formEnergy
  congr 2
  · apply congrArg ENNReal.toReal
    apply GasketInfiniteEnergy.limit_congr
    intro z hz
    let t : Compact := ⟨z,hz⟩
    simp only [Pi.add_apply]
    rw [show planeVersion (restriction (profile u) n w) z = _ from planeVersion_at _ t,
      show planeVersion (restriction (profile v) n w) z = _ from planeVersion_at _ t,
      show planeVersion (restriction (profile (u+v)) n w) z = _ from planeVersion_at _ t]
    exact (hp t).symm
  · apply congrArg ENNReal.toReal
    apply GasketInfiniteEnergy.limit_congr
    intro z hz
    let t : Compact := ⟨z,hz⟩
    simp only [Pi.sub_apply]
    rw [show planeVersion (restriction (profile u) n w) z = _ from planeVersion_at _ t,
      show planeVersion (restriction (profile v) n w) z = _ from planeVersion_at _ t,
      show planeVersion (restriction (profile (u-v)) n w) z = _ from planeVersion_at _ t]
    exact (hm t).symm

theorem sum_pair_tendsto (u v : Domain) :
    Tendsto (fun n : ℕ ↦ ∑ w : Words n,
      GasketWeightedCompact.pair (planeVersion (restriction (profile u) n w))
        (planeVersion (restriction (profile v) n w))) atTop (𝓝 (𝓔 u v)) := by
  rw [polar]
  apply (((sum_cell_tendsto _ (profile_finite (u+v))).sub
    (sum_cell_tendsto _ (profile_finite (u-v)))).div_const 4).congr
  intro n
  simp only [cell_pair_eq]
  rw [← Finset.sum_div,← Finset.sum_sub_distrib]

end BCCK.GasketCellFormLimit
