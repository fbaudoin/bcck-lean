module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The whole spatial Gaussian past and future increments

The Gaussian hypothesis is joint over both time and space. The resulting
independence concerns the entire spatial past, rather than one coordinate's
own past. No boundedness assumption on the covariance kernel is imposed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PAM.GaussianIncrementIndependence

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Joint Gaussianity of the whole spatial past and all future increments,
obtained by finite linear coordinate maps of the original Gaussian field. -/
theorem gaussian_past_future (W : ℝ≥0 → V → Ω → ℝ) (a : ℝ≥0)
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ) :
    IsGaussianProcess
      (Sum.elim (fun p : {p : ℝ≥0 × V // p.1 ≤ a} ↦ W p.1.1 p.1.2)
        (fun q : {q : ℝ≥0 × V // a ≤ q.1} ↦
          fun ω ↦ W q.1.1 q.1.2 ω - W a q.1.2 ω)) μ := by
  classical
  apply hG.of_isGaussianProcess
  intro s
  cases s with
  | inl p =>
    refine ⟨{p.1},
      { toFun := fun x ↦ x ⟨p.1, by simp⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }, ?_⟩
    intro ω
    rfl
  | inr q =>
    refine ⟨{q.1, (a, q.1.2)},
      { toFun := fun x ↦ x ⟨q.1, by simp⟩ - x ⟨(a, q.1.2), by simp⟩
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring }, ?_⟩
    intro ω
    rfl

/-- The centered raw covariance law gives its genuine covariance counterpart.
Square integrability is derived from joint Gaussianity. -/
theorem covariance_eq_min (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    (s t : ℝ≥0) (x y : V) :
    cov[W s x, W t y; μ] = min (s : ℝ) t * Λ x y := by
  have := hG.isProbabilityMeasure
  rw [covariance_eq_sub (hG.hasGaussianLaw_eval (s, x)).memLp_two
    (hG.hasGaussianLaw_eval (t, y)).memLp_two]
  simpa only [Pi.mul_def, hcenter, zero_mul, sub_zero] using hmoment s t x y

/-- Every future spatial increment, jointly as a field, is independent of the
entire spatial past. Independence is derived from the full Gaussian law and
the centered raw `min(s,t) * Λ(x,y)` moment law, not assumed. -/
theorem indepFun_past_future (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (a : ℝ≥0) (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y) :
    IndepFun
      (fun ω (p : {p : ℝ≥0 × V // p.1 ≤ a}) ↦ W p.1.1 p.1.2 ω)
      (fun ω (q : {q : ℝ≥0 × V // a ≤ q.1}) ↦
        W q.1.1 q.1.2 ω - W a q.1.2 ω) μ := by
  have := hG.isProbabilityMeasure
  apply (gaussian_past_future W a hG).indepFun_of_covariance_eq_zero
  · intro p
    exact hG.aemeasurable p.1
  · intro q
    exact (hG.aemeasurable q.1).sub (hG.aemeasurable (a, q.1.2))
  · intro p q
    rw [covariance_fun_sub_right (hG.hasGaussianLaw_eval p.1).memLp_two
      (hG.hasGaussianLaw_eval q.1).memLp_two
      (hG.hasGaussianLaw_eval (a, q.1.2)).memLp_two,
      covariance_eq_min W Λ hG hcenter hmoment,
      covariance_eq_min W Λ hG hcenter hmoment,
      min_eq_left (show (p.1.1 : ℝ) ≤ q.1.1 from p.2.trans q.2),
      min_eq_left (show (p.1.1 : ℝ) ≤ a from p.2), sub_self]

end PAM.GaussianIncrementIndependence
