module
public import BCCK.GasketResolventRecurrence
public import BCCK.ClosedFormYosidaResolvent

/-! # Positivity and full mass for the actual small-parameter resolvents -/

@[expose] public section
open Filter Function MeasureTheory
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace BCCK.GasketSmallResolventMarkov
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketRegularDirichletForm GasketResolventRecurrence

local notation "ν" => normalized
local notation "D" => Domain
local notation "H" => Lp ℝ (2:ℝ≥0∞) ν
local notation "J" => inclusion
local notation "𝓔" => ClosedFormAssociation.energy J
local notation "R" => ClosedFormYosidaResolvent.small J

/-- The actual algebraically constructed small resolvent solves the shifted weak equation. -/
theorem exists_weak_profile (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f : H) :
    ∃ u : D, J u = R δ f ∧ ∀ v : D,
      δ * 𝓔 u v + inner ℝ (J u) (J v) = inner ℝ f (J v) := by
  obtain ⟨u,hu,he⟩ := ClosedFormYosidaResolvent.small_weakGraph J ambient_norm_le δ hδ hδ₁ f
  refine ⟨u,hu,fun v ↦ ?_⟩
  have h := he v
  rw [← hu,real_inner_smul_left,inner_sub_left] at h
  have h' : δ * 𝓔 u v = -(inner ℝ (J u) (J v) - inner ℝ f (J v)) := by
    rw [h,mul_neg,← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
  linarith

/-- Positivity of the actual small resolvent in normalized L². -/
theorem nonnegative (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f : H)
    (hf : ∀ᵐ x ∂ν, 0 ≤ f x) : ∀ᵐ x ∂ν, 0 ≤ (R δ f) x := by
  obtain ⟨u,hu,hw⟩ := exists_weak_profile δ hδ hδ₁ f
  rw [← hu]
  exact (ambient_ae u).mono (fun x hx ↦ hx.symm ▸ nonnegative_of_weak δ hδ.le f hf u hw x)

/-- The actual normalized resolvents preserve the unit interval almost everywhere. -/
theorem unit_interval (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f : H)
    (hf : ∀ᵐ x ∂ν, f x ∈ Set.Icc 0 1) : ∀ᵐ x ∂ν, (R δ f) x ∈ Set.Icc 0 1 := by
  obtain ⟨u,hu,hw⟩ := exists_weak_profile δ hδ hδ₁ f
  rw [← hu]
  exact (ambient_ae u).mono (fun x hx ↦ hx.symm ▸ unit_interval_of_weak δ hδ.le f hf u hw x)

/-- The original small resolvents are conservative on nonnegative integrable data. -/
theorem preserves_mass (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f : H)
    (hf : ∀ᵐ x ∂ν, 0 ≤ f x) (hf₁ : Integrable (f : Space → ℝ) ν) :
    Integrable (R δ f : Space → ℝ) ν ∧ (∫ x, (R δ f) x ∂ν) = ∫ x, f x ∂ν := by
  obtain ⟨u,hu,hw⟩ := exists_weak_profile δ hδ hδ₁ f
  obtain ⟨h₁,h₂⟩ := mass_of_weak δ hδ.le f hf hf₁ u hw
  rw [← hu]
  exact ⟨(integrable_congr (ambient_ae u)).mpr h₁, (integral_congr_ae (ambient_ae u)).trans h₂⟩

end BCCK.GasketSmallResolventMarkov
