module
public import BCCK.SpectralInverseMultiplication
public import PAM.L2BochnerIntegral
/-! # Genuine scalar L² Bochner Fubini from original curve integrability

Actual L² Cauchy--Schwarz and product integrability derive the full pairing
hypothesis needed by the representative integral theorem. The retained spatial
measure may be infinite; no expected absolute spatial L¹ hypothesis is added.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.ScalarL2BochnerFubini
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (ν : Measure A) (μ : Measure B) [SFinite ν] [SFinite μ]

omit [SFinite ν] in
/-- Actual Bochner L¹(L²) and joint scalar representatives derive product pairing integrability. -/
theorem integrable_pairing (F : A → Lp ℝ 2 μ) (f : A × B → ℝ)
    (hF : Integrable F ν) (hf : Measurable f)
    (hrep : ∀ᵐ a ∂ν, F a =ᵐ[μ] (fun b ↦ f (a,b))) (Z : Lp ℝ 2 μ) :
    Integrable (fun q : A × B ↦ Z q.2 * f q) (ν.prod μ) := by
  have hm : AEStronglyMeasurable (fun q : A × B ↦ Z q.2 * f q) (ν.prod μ) :=
    (Lp.aestronglyMeasurable Z).comp_snd.mul hf.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [hrep] with a ha
    have h := L2.integrable_inner (𝕜 := ℝ) Z (F a)
    apply h.congr
    filter_upwards [ha] with b hb
    simp only [Real.inner_apply, hb]
  · apply (hF.norm.const_mul ‖Z‖).mono' hm.norm.integral_prod_right'
    filter_upwards [hrep] with a ha
    rw [Real.norm_of_nonneg (integral_nonneg (fun b ↦ norm_nonneg _))]
    calc
      _ = ∫ b, ‖Z b * F a b‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [ha] with b hb
        rw [hb]
      _ ≤ ‖Z‖ * ‖F a‖ := SpectralInverseMultiplication.integral_norm_mul_le μ Z (F a)


/-- The actual representative integral identifies its genuine Bochner L² class. -/
theorem integral_eq_of_ae_representatives (F : A → Lp ℝ 2 μ) (f : A × B → ℝ)
    (g : Lp ℝ 2 μ) (hF : Integrable F ν) (hf : Measurable f)
    (hrep : ∀ᵐ a ∂ν, F a =ᵐ[μ] (fun b ↦ f (a,b)))
    (hsec : ∀ᵐ b ∂μ, Integrable (fun a ↦ f (a,b)) ν)
    (hg : g =ᵐ[μ] (fun b ↦ ∫ a, f (a,b) ∂ν)) :
    (∫ a, F a ∂ν) = g := by
  apply PAM.L2BochnerIntegral.integral_eq_of_ae_representatives F
    (fun a b ↦ f (a,b)) g hF hrep hsec hg
  intro Z
  simpa only [Real.inner_apply] using integrable_pairing ν μ F f hF hf hrep Z

end BCCK.ScalarL2BochnerFubini
