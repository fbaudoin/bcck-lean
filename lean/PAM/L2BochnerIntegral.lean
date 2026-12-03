module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Identification of Bochner integrals of L² classes by actual representatives -/

@[expose] public section

open MeasureTheory

namespace PAM.L2BochnerIntegral

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {ν : Measure A} {μ : Measure B} [SFinite ν] [SFinite μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Integrable actual representatives identify the Bochner integral of L² classes.
The full product pairing integrability is an explicit premise and is used before
Fubini; this theorem alone does not supply a stochastic Fubini argument. -/
theorem integral_eq_of_ae_representatives (F : A → Lp E 2 μ) (f : A → B → E)
    (g : Lp E 2 μ) (hF : Integrable F ν)
    (hrep : ∀ᵐ a ∂ν, F a =ᵐ[μ] f a)
    (hsec : ∀ᵐ b ∂μ, Integrable (fun a ↦ f a b) ν)
    (hg : g =ᵐ[μ] (fun b ↦ ∫ a, f a b ∂ν))
    (hpair : ∀ Z : Lp E 2 μ,
      Integrable (fun p : A × B ↦ inner ℝ (Z p.2) (f p.1 p.2)) (ν.prod μ)) :
    (∫ a, F a ∂ν) = g := by
  apply ext_inner_left ℝ
  intro Z
  rw [← integral_inner hF Z]
  calc
    _ = ∫ a, ∫ b, inner ℝ (Z b) (f a b) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hrep] with a ha
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha] with b hb
      rw [hb]
    _ = ∫ b, ∫ a, inner ℝ (Z b) (f a b) ∂ν ∂μ :=
      integral_integral_swap (hpair Z)
    _ = inner ℝ Z g := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hsec, hg] with b hb hgb
      rw [integral_inner hb, hgb]

end PAM.L2BochnerIntegral
