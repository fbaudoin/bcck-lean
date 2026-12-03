module
public import BCCK.GasketTransitionContinuity
public import BCCK.GasketMeasurablePathKernel

/-! # Density and bounded nonnegative transition tests for the original path laws -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketTransitionLawIntegration
open GasketDilationSpace GasketNormalizedMeasure GasketCanonicalHeat GasketTransition
open GasketTransitionContinuity GasketContinuousDiffusionLaw GasketMeasurablePathKernel

local notation "ν" => normalized

theorem row_marginal (x : Space) (t : ℝ≥0) :
    (law x).map (fun a : C(ℝ≥0,Space) ↦ a t) = transition t x :=
  evaluation_marginal x t

theorem transition_density (t : ℝ≥0) (ht : 0 < t) (x : Space)
    (A : Set Space) (hA : MeasurableSet A) :
    (law x).real ((fun a : C(ℝ≥0,Space) ↦ a t) ⁻¹' A) =
      ∫ y in A, kernel t x y ∂ν := by
  have hm := Measure.map_apply (μ := law x) (ContinuousMap.measurable_eval t) hA
  rw [row_marginal x t] at hm
  rw [Measure.real,← hm,transition_apply_pos t ht x A hA]
  symm
  have hK := (integrable_row t ht x).integrableOn (s := A)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
    (nonnegative_kernel t ht x)) hK.aestronglyMeasurable]
  rfl

theorem continuous_lintegral (g : Space → ℝ≥0∞) (hg : Continuous g)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (hgb : ∀ y, g y ≤ B) :
    ContinuousOn (fun v : ℝ≥0 × Space ↦ ∫⁻ y, g y ∂transition v.1 v.2) {v | 0 < v.1} := by
  let f (z : Space) := (g z).toReal
  have hf : Measurable f := ENNReal.measurable_toReal.comp hg.measurable
  have hfb (z : Space) : ‖f z‖ ≤ B.toReal := by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hB (hgb z)
  have hei (t : ℝ≥0) (x : Space) :
      (∫⁻ y, g y ∂transition t x) = ENNReal.ofReal (∫ y, f y ∂transition t x) := by
    have h : Integrable f (transition t x) :=
      Integrable.of_bound hf.aestronglyMeasurable B.toReal (Eventually.of_forall hfb)
    rw [ofReal_integral_eq_lintegral_ofReal h
      (Eventually.of_forall (fun _ ↦ ENNReal.toReal_nonneg))]
    exact lintegral_congr (fun z ↦
      (ENNReal.ofReal_toReal ((hgb z).trans_lt hB.lt_top).ne).symm)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let J := {v : ℝ≥0 × Space | 0 < v.1}
  let F (a : J) : Set.Ioi (0 : ℝ≥0) × Space := (⟨a.1.1,a.2⟩,a.1.2)
  have hF : Continuous F := by fun_prop
  have hc := ENNReal.continuous_ofReal.comp ((continuous_average f hf B.toReal hfb).comp hF)
  have he : (fun a : J ↦ ∫⁻ y, g y ∂transition a.1.1 a.1.2) =
      (fun a : J ↦ ENNReal.ofReal (∫ y, f y ∂transition (F a).1 (F a).2)) :=
    funext fun a ↦ hei a.1.1 a.1.2
  change Continuous (fun a : J ↦ ∫⁻ y, g y ∂transition a.1.1 a.1.2)
  rw [he]
  exact hc

end BCCK.GasketTransitionLawIntegration
