module

public import BCCK.SourceHeatKernelComposition
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Stochastic completeness as the dual action on the constant one -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace BCCK.SourceHeatConservation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (s : SourceHeatKernelProperties.SemigroupData μ p)

omit [MetricSpace X] [BorelSpace X] [SigmaFinite μ] in
/-- The positive-time operator applied to a finite-measure indicator has the
original row's restricted mass as its positive representative. -/
theorem indicator_row (t : ℝ≥0) (ht : 0 < t) (A : Set X) (hA : MeasurableSet A)
    (hfin : μ A < ⊤) (hpm : Measurable (Function.uncurry (p t)))
    (hn : ∀ x y, 0 ≤ p t x y) (B : ℝ) (hb : ∀ x y, ‖p t x y‖ ≤ B) :
    let hI := memLp_indicator_const (2:ℝ≥0∞) hA.nullMeasurableSet (1:ℝ) (.inr hfin.ne)
    (fun x ↦ ∫⁻ y in A, ENNReal.ofReal (p t x y) ∂μ) =ᵐ[μ]
      (fun x ↦ ENNReal.ofReal (s.operator t (hI.toLp (A.indicator (fun _ ↦ 1))) x)) := by
  let i := A.indicator (fun _ : X ↦ (1:ℝ))
  let hI := memLp_indicator_const (2:ℝ≥0∞) hA.nullMeasurableSet (1:ℝ) (.inr hfin.ne)
  let f := hI.toLp i
  change (fun x ↦ ∫⁻ y in A, ENNReal.ofReal (p t x y) ∂μ) =ᵐ[μ]
    (fun x ↦ ENNReal.ofReal (s.operator t f x))
  have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  filter_upwards [s.kernel t ht f] with x hx
  have hp : Measurable (p t x) := hpm.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (p t x) (μ.restrict A) :=
    (integrable_const B).mono' hp.aestronglyMeasurable (ae_of_all _ (hb x))
  have he : (∫ y, p t x y * f y ∂μ) = ∫ y in A, p t x y ∂μ := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hI.coeFn_toLp] with y hy
    change (f : X → ℝ) y = _ at hy
    rw [hy]
    by_cases h : y ∈ A <;> simp [h]
  change s.operator t f x = ∫ y, p t x y * f y ∂μ at hx
  rw [hx, he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hn x))]

omit [MetricSpace X] [BorelSpace X] in
/-- The usual dual conservation identity on all finite-measure indicator
tests yields the almost-everywhere constant-one extended heat row. -/
theorem rowMass_ae_one (t : ℝ≥0) (ht : 0 < t)
    (hpm : Measurable (Function.uncurry (p t))) (hn : ∀ x y, 0 ≤ p t x y)
    (hsym : ∀ x y, p t x y = p t y x) (B : ℝ) (hb : ∀ x y, ‖p t x y‖ ≤ B)
    (preserves : ∀ A : Set X, ∀ hA : MeasurableSet A, ∀ hfin : μ A < ⊤,
      let hI := memLp_indicator_const (2:ℝ≥0∞) hA.nullMeasurableSet (1:ℝ) (.inr hfin.ne)
      let f := hI.toLp (A.indicator (fun _ ↦ 1))
      Integrable (s.operator t f : X → ℝ) μ ∧
        (∀ᵐ x ∂μ, 0 ≤ s.operator t f x) ∧
        (∫ x, s.operator t f x ∂μ) = (μ A).toReal) :
    (fun x ↦ ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) =ᵐ[μ] fun _ ↦ 1 := by
  have hp : Measurable (fun q : X × X ↦ ENNReal.ofReal (p t q.1 q.2)) :=
    hpm.ennreal_ofReal
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Measurable.lintegral_prod_right hp) measurable_const
  intro A hA hfin
  obtain ⟨hi, hp', he⟩ := preserves A hA hfin
  calc
    (∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ ∂μ) =
        ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (p t y x) ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      exact lintegral_congr (fun y ↦ congrArg ENNReal.ofReal (hsym x y))
    _ = ∫⁻ y, ∫⁻ x in A, ENNReal.ofReal (p t y x) ∂μ ∂μ :=
      lintegral_lintegral_swap (hp.comp measurable_swap).aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (s.operator t
          ((memLp_indicator_const (2:ℝ≥0∞) hA.nullMeasurableSet (1:ℝ)
            (.inr hfin.ne)).toLp (A.indicator (fun _ ↦ 1))) y) ∂μ :=
      lintegral_congr_ae (indicator_row μ p s t ht A hA hfin hpm hn B hb)
    _ = ∫⁻ y in A, (1:ℝ≥0∞) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hp', he, ENNReal.ofReal_toReal hfin.ne,
        lintegral_const, one_mul, Measure.restrict_apply_univ]

end BCCK.SourceHeatConservation
