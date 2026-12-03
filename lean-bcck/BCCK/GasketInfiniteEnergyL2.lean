module
public import BCCK.GasketInfiniteEnergyLimits
public import BCCK.GasketNormalizedMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Local uniform control by the actual gasket (L^2) norm and energy -/

@[expose] public section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketInfiniteEnergyL2
open GasketDilationSpace GasketAddresses GasketInfinitePaths GasketSpatialCovers
  GasketNormalizedMeasure

local notation "μ" => normalized
local notation "E" => GasketInfiniteEnergy.energy

/-- Compact mass one lets the true (L^2) norm control a value on the compact. -/
theorem exists_small_value (u : Space → ℝ) (hu : MemLp u 2 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Compact, |u (inclusion y)| < ‖hu.toLp u‖+ε := by
  classical
  by_contra! h
  let c := ‖hu.toLp u‖+ε
  have hc : 0 ≤ c := add_nonneg (norm_nonneg _) hε.le
  let f : Space → ℝ := embeddedCompact.indicator (fun _ ↦ c)
  have hs := compact_embedded.measurableSet
  have hf : AEStronglyMeasurable f μ :=
    (stronglyMeasurable_const.indicator hs).aestronglyMeasurable
  have hm : eLpNorm f 2 μ ≤ eLpNorm u 2 μ := by
    apply eLpNorm_mono hf
    intro x
    by_cases hx : x ∈ embeddedCompact
    · obtain ⟨y,rfl⟩ := hx
      rw [show f (inclusion y) = c from indicator_of_mem (mem_range_self _) _,
        Real.norm_eq_abs,abs_of_nonneg hc,Real.norm_eq_abs]
      exact h y
    · rw [show f x = 0 from indicator_of_notMem hx _,norm_zero]
      exact norm_nonneg _
  rw [show eLpNorm f 2 μ = ‖c‖ₑ by
    exact (eLpNorm_indicator_const hs.nullMeasurableSet (by norm_num) (by norm_num)).trans
      (by rw [compact_mass,ENNReal.one_rpow,mul_one])] at hm
  have hh := ENNReal.toReal_mono hu.eLpNorm_ne_top hm
  rw [enorm_eq_nnnorm,ENNReal.coe_toReal] at hh
  change ‖c‖ ≤ (eLpNorm u 2 μ).toReal at hh
  rw [Real.norm_eq_abs,abs_of_nonneg hc] at hh
  have hl : ‖hu.toLp u‖ = (eLpNorm u 2 μ).toReal := Lp.norm_toLp u hu
  rw [← hl] at hh
  change ‖hu.toLp u‖+ε ≤ ‖hu.toLp u‖ at hh
  linarith

/-- An absolute value on any actual copy is controlled by the (L^2) norm and the
resistance on that copy and the base compact. -/
theorem local_uniform_bound (u : Space → ℝ) (hc : Continuous u) (hu : MemLp u 2 μ)
    (hf : E u < ∞) (m : ℤ) (x : Compact) :
    |u (dilation m (inclusion x))| ≤ ‖hu.toLp u‖ +
      Real.sqrt (E u).toReal + Real.sqrt (((5/3:ℝ)^m) * (E u).toReal) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨y,hy⟩ := exists_small_value u hu ε hε
  have h0 := GasketInfiniteEnergyLimits.oscillation u hc hf 0 y
  rw [zpow_zero,one_mul] at h0
  have hd : dilation 0 (inclusion y) = inclusion y := by
    apply Subtype.ext
    change ((2:ℝ)^(0:ℤ)) • (inclusion y).val = (inclusion y).val
    rw [zpow_zero,one_smul]
  rw [hd] at h0
  have hm := GasketInfiniteEnergyLimits.oscillation u hc hf m x
  have he := abs_add_le (u (dilation m (inclusion x)) - u zero) (u zero - u (inclusion y))
  rw [sub_add_sub_cancel,abs_sub_comm (u zero)] at he
  have ha := abs_add_le (u (dilation m (inclusion x)) - u (inclusion y)) (u (inclusion y))
  rw [sub_add_cancel] at ha
  linarith

end BCCK.GasketInfiniteEnergyL2
