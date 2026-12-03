module
public import BCCK.HeatWindowWeightSections
public import BCCK.ShiftedPowerWindow
public import BCCK.DeterministicEnergyProfiles

/-! # Original white squared weights of the three source heat increments -/
@[expose] public section
open MeasureTheory Filter Set
noncomputable section
set_option quotPrecheck false
namespace BCCK.WhiteHeatIncrementEnergy

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2)) (T : ℝ)

local notation "νT" => volume.restrict (Ioc (0 : ℝ) T)

include hp in
/-- The spatial increment has a genuine white square mass bounded by its terminal profile. -/
theorem space (c a t : ℝ) (hc : 0 ≤ c) (ha : -1 < a) (ht : 0 ≤ t) (htT : t ≤ T) (x y : X)
    (hb : ∀ v > 0,
      Integrable (fun z ↦ (p v x z - p v y z)^2) μ ∧
      (∫ z, (p v x z - p v y z)^2 ∂μ) ≤ c*v^a) :
    Integrable (fun q ↦ (HeatIncrementWeights.space p t x y q)^2) ((νT).prod μ) ∧
      (∫ q, (HeatIncrementWeights.space p t x y q)^2 ∂(νT).prod μ) ≤ c*(t^(a+1)/(a+1)) := by
  have hpw := ShiftedPowerWindow.profile_integral T c a 0 t ha le_rfl ht htT
  have hl (u : ℝ) : Integrable (fun z ↦ (HeatIncrementWeights.space p t x y (u,z))^2) μ ∧
      (∫ z, (HeatIncrementWeights.space p t x y (u,z))^2 ∂μ) ≤
        ShiftedPowerWindow.profile c a 0 t u := by
    by_cases hu : u ∈ Ioo (0 : ℝ) t
    · have he := congrArg (fun f : X → ℝ ↦ fun z ↦ f z ^ (2 : ℕ))
        (HeatWindowWeightSections.space_section p t u x y hu)
      rw [he, ShiftedPowerWindow.profile,
        indicator_of_mem (show u ∈ Ioc (0 : ℝ) t from ⟨hu.1,hu.2.le⟩)]
      exact hb (t-u) (sub_pos.mpr hu.2)
    · have he := congrArg (fun f : X → ℝ ↦ fun z ↦ f z ^ (2 : ℕ))
        (HeatWindowWeightSections.space_zero p t u x y hu)
      rw [he]
      simp only [Pi.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero _ _ _,ShiftedPowerWindow.profile_nonneg c a 0 t hc u⟩
  have h := DeterministicEnergyProfiles.white_le νT μ (HeatIncrementWeights.space p t x y)
    (HeatIncrementWeights.measurable_space p hp t x y) _ hpw.1
    (Eventually.of_forall (fun u ↦ (hl u).1)) (Eventually.of_forall (fun u ↦ (hl u).2))
  rwa [hpw.2, sub_zero] at h

include hp in
/-- The earlier time difference has a genuine white square mass with the preterminal exponent. -/
theorem time (c a s t : ℝ) (hc : 0 ≤ c) (ha : -1 < a) (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) (y : X)
    (hb : ∀ u ∈ Ioo (0 : ℝ) s,
      Integrable (fun z ↦ (p (t-u) y z - p (s-u) y z)^2) μ ∧
      (∫ z, (p (t-u) y z - p (s-u) y z)^2 ∂μ) ≤ c*(s-u)^a) :
    Integrable (fun q ↦ (HeatIncrementWeights.time p t s y q)^2) ((νT).prod μ) ∧
      (∫ q, (HeatIncrementWeights.time p t s y q)^2 ∂(νT).prod μ) ≤ c*(s^(a+1)/(a+1)) := by
  have hpw := ShiftedPowerWindow.profile_integral T c a 0 s ha le_rfl hs (hst.trans htT)
  have hl (u : ℝ) : Integrable (fun z ↦ (HeatIncrementWeights.time p t s y (u,z))^2) μ ∧
      (∫ z, (HeatIncrementWeights.time p t s y (u,z))^2 ∂μ) ≤
        ShiftedPowerWindow.profile c a 0 s u := by
    by_cases hu : u ∈ Ioo (0 : ℝ) s
    · have he := congrArg (fun f : X → ℝ ↦ fun z ↦ f z ^ (2 : ℕ))
        (HeatWindowWeightSections.time_section p t s u y hst hu)
      rw [he, ShiftedPowerWindow.profile,
        indicator_of_mem (show u ∈ Ioc (0 : ℝ) s from ⟨hu.1,hu.2.le⟩)]
      exact hb u hu
    · have he := congrArg (fun f : X → ℝ ↦ fun z ↦ f z ^ (2 : ℕ))
        (HeatWindowWeightSections.time_zero p t s u y hu)
      rw [he]
      simp only [Pi.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero _ _ _,ShiftedPowerWindow.profile_nonneg c a 0 s hc u⟩
  have h := DeterministicEnergyProfiles.white_le νT μ (HeatIncrementWeights.time p t s y)
    (HeatIncrementWeights.measurable_time p hp t s y) _ hpw.1
    (Eventually.of_forall (fun u ↦ (hl u).1)) (Eventually.of_forall (fun u ↦ (hl u).2))
  rwa [hpw.2, sub_zero] at h

include hp in
/-- The original white short interval has its actual integrated lag exponent. -/
theorem short (c a s t : ℝ) (hc : 0 ≤ c) (ha : -1 < a) (hs : 0 < s)
    (hst : s ≤ t) (htT : t ≤ T) (y : X)
    (hb : ∀ v > 0, Integrable (fun z ↦ (p v y z)^2) μ ∧
      (∫ z, (p v y z)^2 ∂μ) ≤ c*v^a) :
    Integrable (fun q ↦ (HeatIncrementWeights.short p t s y q)^2) ((νT).prod μ) ∧
      (∫ q, (HeatIncrementWeights.short p t s y q)^2 ∂(νT).prod μ) ≤ c*((t-s)^(a+1)/(a+1)) := by
  have hpw := ShiftedPowerWindow.profile_integral T c a s t ha hs.le hst htT
  have hl : ∀ᵐ u ∂νT, Integrable (fun z ↦ (HeatIncrementWeights.short p t s y (u,z))^2) μ ∧
      (∫ z, (HeatIncrementWeights.short p t s y (u,z))^2 ∂μ) ≤
        ShiftedPowerWindow.profile c a s t u := by
    filter_upwards [HeatWindowWeightSections.ae_ne_endpoint T s] with u hne
    by_cases hu : u ∈ Ico s t
    · have he := congrArg (fun f : X → ℝ ↦ fun z ↦ f z ^ (2 : ℕ))
        (HeatWindowWeightSections.short_section p t s u y hs hu)
      rw [he, ShiftedPowerWindow.profile,
        indicator_of_mem (show u ∈ Ioc s t from ⟨lt_of_le_of_ne hu.1 hne.symm,hu.2.le⟩)]
      exact hb (t-u) (sub_pos.mpr hu.2)
    · have he := congrArg (fun f : X → ℝ ↦ fun z ↦ f z ^ (2 : ℕ))
        (HeatWindowWeightSections.short_zero p t s u y hu)
      rw [he]
      simp only [Pi.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero _ _ _,ShiftedPowerWindow.profile_nonneg c a s t hc u⟩
  have h := DeterministicEnergyProfiles.white_le νT μ (HeatIncrementWeights.short p t s y)
    (HeatIncrementWeights.measurable_short p hp t s y) _ hpw.1
    (hl.mono (fun _ h ↦ h.1)) (hl.mono (fun _ h ↦ h.2))
  rwa [hpw.2] at h

end BCCK.WhiteHeatIncrementEnergy
