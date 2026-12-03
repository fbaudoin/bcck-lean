module
public import BCCK.PositiveAverageMoments

/-! # A deterministic majorant for actual pathwise bracket moments -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section
namespace BCCK.WeightedBracketMoments

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {ρ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Nonnegative brackets below an actual weighted average have the corresponding ordinary moment. -/
theorem moment_le {A : Z → ℝ} (hmA : Measurable A) (hnA : ∀ z, 0 ≤ A z)
    (hiA : Integrable A ρ) {B : Z × Ω → ℝ} (hmB : Measurable B) (hnB : ∀ q, 0 ≤ B q)
    (p : ℝ) (hp : 1 ≤ p) (C : ℝ)
    (hiB : ∀ z, Integrable (fun ω ↦ B (z,ω)^p) P)
    (hbB : ∀ z, (∫ ω, B (z,ω)^p ∂P) ≤ C)
    {Q : Ω → ℝ} (hmQ : AEMeasurable Q P)
    (hQ : ∀ᵐ ω ∂P, 0 ≤ Q ω ∧ Q ω ≤ ∫ z, A z * B (z,ω) ∂ρ) :
    Integrable (fun ω ↦ (Q ω)^p) P ∧
      (∫ ω, (Q ω)^p ∂P) ≤ C*(∫ z, A z ∂ρ)^p := by
  have hW := PositiveAverageMoments.weighted_le hmA hnA hiA hmB hnB p hp C hiB hbB
  have hpow : ∀ᵐ ω ∂P, 0 ≤ Q ω ^ p ∧
      Q ω ^ p ≤ (∫ z, A z * B (z,ω) ∂ρ)^p := by
    filter_upwards [hQ] with ω hω
    exact ⟨Real.rpow_nonneg hω.1 _, Real.rpow_le_rpow hω.1 hω.2 (zero_le_one.trans hp)⟩
  have hI : Integrable (fun ω ↦ Q ω ^ p) P :=
    hW.1.mono' (hmQ.pow_const p).aestronglyMeasurable
      (hpow.mono (fun ω hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2))
  exact ⟨hI,(integral_mono_ae hI hW.1 (hpow.mono (fun _ h ↦ h.2))).trans hW.2⟩

/-- The root of the absolute moment bound has the exact squared-norm scaling. -/
theorem moment_root_le {p c M D I : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hI : 0 ≤ I) (h : I ≤ c*M*D^(p/2)) :
    I^(2/p) ≤ c^(2/p) * M^(2/p) * D := by
  have hh := Real.rpow_le_rpow hI h (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp.le)
  rw [Real.mul_rpow (mul_nonneg hc hM) (Real.rpow_nonneg hD _), Real.mul_rpow hc hM,
    ← Real.rpow_mul hD] at hh
  have he : p/2*(2/p) = 1 := by field_simp
  rwa [he,Real.rpow_one] at hh

/-- The squared sample raised to half the order equals its absolute moment integrand. -/
theorem square_rpow (a p : ℝ) : (a ^ (2 : ℕ)) ^ (p / 2) = |a| ^ p := by
  rw [← sq_abs a, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  push_cast
  congr 1
  ring

end BCCK.WeightedBracketMoments
