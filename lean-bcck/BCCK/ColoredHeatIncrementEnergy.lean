module
public import BCCK.HeatWindowWeightSections
public import BCCK.ShiftedPowerWindow
public import BCCK.DeterministicEnergyProfiles

/-! # Finite original colored covariance masses for the three heat increments -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.ColoredHeatIncrementEnergy

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  {K : X → X → ℝ≥0∞} (p : ℝ → X → X → ℝ) (T : ℝ)
local notation "ν" => volume.restrict (Ioc (0 : ℝ) T)
local notation "e" => AdmissibleTests.energy μ K
local notation "E" => AdmissibleJointFields.energy ν μ (K := K)

private theorem zero_energy : e (0 : X → ℝ) = 0 := by
  simp only [AdmissibleTests.energy,Pi.zero_apply,abs_zero,ENNReal.ofReal_zero,zero_mul,lintegral_zero]

/-- The spatial term has its exact terminal power mass bound. -/
theorem space (c a t : ℝ) (hc : 0 ≤ c) (ha : -1 < a) (ht : 0 ≤ t) (htT : t ≤ T) (x y : X)
    (hb : ∀ v > 0, e (fun z ↦ p v x z - p v y z) ≤ ENNReal.ofReal (c*v^a)) :
    E (HeatIncrementWeights.space p t x y) < ∞ ∧
      (E (HeatIncrementWeights.space p t x y)).toReal ≤ c*(t^(a+1)/(a+1)) := by
  have hp := ShiftedPowerWindow.profile_integral T c a 0 t ha le_rfl ht htT
  have hl : ∀ᵐ u ∂ν, e (fun z ↦ HeatIncrementWeights.space p t x y (u,z)) ≤
      ENNReal.ofReal (ShiftedPowerWindow.profile c a 0 t u) := by
    apply Eventually.of_forall
    intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) t
    · rw [HeatWindowWeightSections.space_section p t u x y hu,ShiftedPowerWindow.profile,
        indicator_of_mem (show u ∈ Ioc (0 : ℝ) t from ⟨hu.1,hu.2.le⟩)]
      exact hb (t-u) (sub_pos.mpr hu.2)
    · rw [HeatWindowWeightSections.space_zero p t u x y hu,zero_energy]
      exact bot_le
  have h := DeterministicEnergyProfiles.colored_le ν μ (HeatIncrementWeights.space p t x y)
    (ShiftedPowerWindow.profile c a 0 t) hp.1 (Eventually.of_forall
      (ShiftedPowerWindow.profile_nonneg c a 0 t hc)) hl
  rw [hp.2,sub_zero] at h
  exact h

/-- The earlier time difference has its exact original preterminal power mass. -/
theorem time (c a s t : ℝ) (hc : 0 ≤ c) (ha : -1 < a) (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) (y : X)
    (hb : ∀ u ∈ Ioo (0 : ℝ) s, e (fun z ↦ p (t-u) y z - p (s-u) y z) ≤
      ENNReal.ofReal (c*(s-u)^a)) :
    E (HeatIncrementWeights.time p t s y) < ∞ ∧
      (E (HeatIncrementWeights.time p t s y)).toReal ≤ c*(s^(a+1)/(a+1)) := by
  have hp := ShiftedPowerWindow.profile_integral T c a 0 s ha le_rfl hs (hst.trans htT)
  have hl : ∀ᵐ u ∂ν, e (fun z ↦ HeatIncrementWeights.time p t s y (u,z)) ≤
      ENNReal.ofReal (ShiftedPowerWindow.profile c a 0 s u) := by
    apply Eventually.of_forall
    intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) s
    · rw [HeatWindowWeightSections.time_section p t s u y hst hu,ShiftedPowerWindow.profile,
        indicator_of_mem (show u ∈ Ioc (0 : ℝ) s from ⟨hu.1,hu.2.le⟩)]
      exact hb u hu
    · rw [HeatWindowWeightSections.time_zero p t s u y hu,zero_energy]
      exact bot_le
  have h := DeterministicEnergyProfiles.colored_le ν μ (HeatIncrementWeights.time p t s y)
    (ShiftedPowerWindow.profile c a 0 s) hp.1 (Eventually.of_forall
      (ShiftedPowerWindow.profile_nonneg c a 0 s hc)) hl
  rw [hp.2,sub_zero] at h
  exact h

/-- The short interval term has exactly the integrated lag exponent on its genuine window. -/
theorem short (c a s t : ℝ) (hc : 0 ≤ c) (ha : -1 < a) (hs : 0 < s)
    (hst : s ≤ t) (htT : t ≤ T) (y : X)
    (hb : ∀ v > 0, e (p v y) ≤ ENNReal.ofReal (c*v^a)) :
    E (HeatIncrementWeights.short p t s y) < ∞ ∧
      (E (HeatIncrementWeights.short p t s y)).toReal ≤ c*((t-s)^(a+1)/(a+1)) := by
  have hp := ShiftedPowerWindow.profile_integral T c a s t ha hs.le hst htT
  have hl : ∀ᵐ u ∂ν, e (fun z ↦ HeatIncrementWeights.short p t s y (u,z)) ≤
      ENNReal.ofReal (ShiftedPowerWindow.profile c a s t u) := by
    filter_upwards [HeatWindowWeightSections.ae_ne_endpoint T s] with u hne
    by_cases hu : u ∈ Ico s t
    · rw [HeatWindowWeightSections.short_section p t s u y hs hu,ShiftedPowerWindow.profile,
        indicator_of_mem (show u ∈ Ioc s t from ⟨lt_of_le_of_ne hu.1 hne.symm,hu.2.le⟩)]
      exact hb (t-u) (sub_pos.mpr hu.2)
    · rw [HeatWindowWeightSections.short_zero p t s u y hu,zero_energy]
      exact bot_le
  have h := DeterministicEnergyProfiles.colored_le ν μ (HeatIncrementWeights.short p t s y)
    (ShiftedPowerWindow.profile c a s t) hp.1 (Eventually.of_forall
      (ShiftedPowerWindow.profile_nonneg c a s t hc)) hl
  rw [hp.2] at h
  exact h

end BCCK.ColoredHeatIncrementEnergy
