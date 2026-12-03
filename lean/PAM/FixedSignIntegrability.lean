module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fixed-sign time sections and unconditional spatial convergence

For real sections whose sign is fixed almost everywhere in time, the integral
of the norm is the norm of the integral. Thus unconditional convergence of the
signed integrated spatial series gives genuine product integrability, provided
all time sections are integrable. That explicit hypothesis excludes default
values assigned to nonintegrable Bochner integrals.
-/

@[expose] public section

open MeasureTheory

namespace PAM.FixedSignIntegrability

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- A real time section with one almost-everywhere sign has no cancellation in its integral. -/
theorem integral_norm_eq_norm_integral_of_fixedSign {f : S → ℝ}
    (hsign : (∀ᵐ s ∂ν, 0 ≤ f s) ∨ (∀ᵐ s ∂ν, f s ≤ 0)) :
    (∫ s, ‖f s‖ ∂ν) = ‖∫ s, f s ∂ν‖ := by
  rcases hsign with hs | hs
  · calc
      (∫ s, ‖f s‖ ∂ν) = ∫ s, f s ∂ν :=
        integral_congr_ae (hs.mono (fun _ h ↦ Real.norm_of_nonneg h))
      _ = ‖∫ s, f s ∂ν‖ := (Real.norm_of_nonneg (integral_nonneg_of_ae hs)).symm
  · calc
      (∫ s, ‖f s‖ ∂ν) = ∫ s, -f s ∂ν :=
        integral_congr_ae (hs.mono (fun _ h ↦ Real.norm_of_nonpos h))
      _ = -(∫ s, f s ∂ν) := integral_neg _
      _ = ‖∫ s, f s ∂ν‖ := (Real.norm_of_nonpos (integral_nonpos_of_ae hs)).symm

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- Unconditional convergence of signed integrated sections implies summability of their
norm integrals when each section has a fixed almost-everywhere sign. The sign may depend on
its spatial index. -/
theorem summable_integral_norm_of_fixedSign {F : Y × S → ℝ}
    (hsign : ∀ y, (∀ᵐ s ∂ν, 0 ≤ F (y, s)) ∨ (∀ᵐ s ∂ν, F (y, s) ≤ 0))
    (hsum : Summable (fun y ↦ ∫ s, F (y, s) ∂ν)) :
    Summable (fun y ↦ ∫ s, ‖F (y, s)‖ ∂ν) := by
  simpa only [integral_norm_eq_norm_integral_of_fixedSign (hsign _)] using hsum.norm

variable [SFinite ν]

/-- Fixed-sign, genuinely integrable time sections turn unconditional convergence of the
signed integrated spatial series into actual counting-times-time product integrability. -/
theorem integrable_prod_of_fixedSign {F : Y × S → ℝ}
    (hF : AEStronglyMeasurable F (Measure.count.prod ν))
    (hsection : ∀ y, Integrable (fun s ↦ F (y, s)) ν)
    (hsign : ∀ y, (∀ᵐ s ∂ν, 0 ≤ F (y, s)) ∨ (∀ᵐ s ∂ν, F (y, s) ≤ 0))
    (hsum : Summable (fun y ↦ ∫ s, F (y, s) ∂ν)) :
    Integrable F (Measure.count.prod ν) := by
  apply (integrable_prod_iff hF).mpr
  refine ⟨Filter.Eventually.of_forall hsection, integrable_count_iff.mpr ?_⟩
  have hs := summable_integral_norm_of_fixedSign hsign hsum
  convert hs using 1
  ext y
  exact Real.norm_of_nonneg (integral_nonneg (fun s ↦ norm_nonneg (F (y, s))))

/-- Under explicit section integrability and a fixed sign in each section, signed-series
summability is equivalent to genuine product integrability. -/
theorem integrable_prod_iff_summable_of_fixedSign {F : Y × S → ℝ}
    (hF : AEStronglyMeasurable F (Measure.count.prod ν))
    (hsection : ∀ y, Integrable (fun s ↦ F (y, s)) ν)
    (hsign : ∀ y, (∀ᵐ s ∂ν, 0 ≤ F (y, s)) ∨ (∀ᵐ s ∂ν, F (y, s) ≤ 0)) :
    Integrable F (Measure.count.prod ν) ↔ Summable (fun y ↦ ∫ s, F (y, s) ∂ν) := by
  constructor
  · intro hi
    exact summable_norm_iff.mp (integrable_count_iff.mp hi.integral_prod_left)
  · exact integrable_prod_of_fixedSign hF hsection hsign

/-- A supplied finite-set sum limit also suffices for product integrability. Here `HasSum`
uses the net of all finite spatial subsets, not one ordered enumeration. -/
theorem integrable_prod_of_hasSum_fixedSign {F : Y × S → ℝ} {a : ℝ}
    (hF : AEStronglyMeasurable F (Measure.count.prod ν))
    (hsection : ∀ y, Integrable (fun s ↦ F (y, s)) ν)
    (hsign : ∀ y, (∀ᵐ s ∂ν, 0 ≤ F (y, s)) ∨ (∀ᵐ s ∂ν, F (y, s) ≤ 0))
    (hsum : HasSum (fun y ↦ ∫ s, F (y, s) ∂ν) a) :
    Integrable F (Measure.count.prod ν) :=
  integrable_prod_of_fixedSign hF hsection hsign hsum.summable

/-- When the signed integrated sections have a specified unconditional sum, the genuine
product integral has exactly that value. -/
theorem integral_prod_eq_of_hasSum_fixedSign [Countable Y] {F : Y × S → ℝ} {a : ℝ}
    (hF : AEStronglyMeasurable F (Measure.count.prod ν))
    (hsection : ∀ y, Integrable (fun s ↦ F (y, s)) ν)
    (hsign : ∀ y, (∀ᵐ s ∂ν, 0 ≤ F (y, s)) ∨ (∀ᵐ s ∂ν, F (y, s) ≤ 0))
    (hsum : HasSum (fun y ↦ ∫ s, F (y, s) ∂ν) a) :
    (∫ p, F p ∂(Measure.count.prod ν)) = a := by
  have hi := integrable_prod_of_hasSum_fixedSign hF hsection hsign hsum
  rw [integral_prod _ hi, integral_countable hi.integral_prod_left]
  simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    using hsum.tsum_eq

end PAM.FixedSignIntegrability
