module

public import PAM.L2StochasticLimit
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian laws under actual scalar L² limits

Convergence in L² gives convergence in measure. Every subsequence then has an
almost everywhere convergent subsequence, and bounded convergence transports
characteristic functions. Continuity of both moments identifies the Gaussian
law of the limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace PAM.GaussianL2Closure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The characteristic function of an actual real L² representative is its
bounded exponential expectation. -/
theorem charFun_map (X : Lp ℝ 2 μ) (t : ℝ) :
    charFun (μ.map (X : Ω → ℝ)) t =
      ∫ ω, Complex.exp (((X ω * t : ℝ) : ℂ) * Complex.I) ∂μ := by
  rw [charFun_apply, integral_map (Lp.aestronglyMeasurable X).aemeasurable (by fun_prop)]
  simp only [Real.inner_apply]

/-- Actual L² convergence implies pointwise convergence of the laws'
characteristic functions, without Gaussianity assumptions. -/
theorem tendsto_charFun_map (X : ℕ → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hX : Tendsto X atTop (𝓝 S)) (t : ℝ) :
    Tendsto (fun n ↦ charFun (μ.map (X n : Ω → ℝ)) t) atTop
      (𝓝 (charFun (μ.map (S : Ω → ℝ)) t)) := by
  simp only [charFun_map]
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hX.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    (fun n ↦ ?_) (integrable_const 1) (fun n ↦ ?_) ?_⟩
  · fun_prop
  · exact ae_of_all _ (fun ω ↦ by simp [Complex.norm_exp])
  · filter_upwards [hae] with ω hω
    have hc : Continuous (fun a : ℝ ↦ Complex.exp (((a * t : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact hc.continuousAt.tendsto.comp hω

/-- Real L² variance is expressed in terms of continuous L² functionals. -/
theorem variance_eq_norm_sq_sub_mean_sq (X : Lp ℝ 2 μ) :
    variance (X : Ω → ℝ) μ = ‖X‖ ^ 2 - (∫ ω, X ω ∂μ) ^ 2 := by
  rw [variance_eq_sub (Lp.memLp X)]
  congr 1
  rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
  simp only [Pi.pow_apply, pow_two]

/-- Variance is continuous under actual real L² convergence. -/
theorem tendsto_variance (X : ℕ → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hX : Tendsto X atTop (𝓝 S)) :
    Tendsto (fun n ↦ variance (X n : Ω → ℝ) μ) atTop
      (𝓝 (variance (S : Ω → ℝ) μ)) := by
  simp only [variance_eq_norm_sq_sub_mean_sq]
  exact (hX.norm.pow 2).sub ((L2StochasticLimit.tendsto_integral X S hX).pow 2)

/-- A real L² limit of actual Gaussian random variables is Gaussian. -/
theorem hasGaussianLaw_of_tendsto (X : ℕ → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hX : Tendsto X atTop (𝓝 S)) (hG : ∀ n, HasGaussianLaw (X n : Ω → ℝ) μ) :
    HasGaussianLaw (S : Ω → ℝ) μ := by
  apply (hasGaussianLaw_iff_charFun_map_eq (Lp.aestronglyMeasurable S).aemeasurable).mpr
  intro t
  have hm := L2StochasticLimit.tendsto_integral X S hX
  have hv := tendsto_variance X S hX
  have hexp : Tendsto (fun n ↦ Complex.exp
      (((t * (∫ ω, X n ω ∂μ) : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * variance (X n : Ω → ℝ) μ : ℝ) : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (((t * (∫ ω, S ω ∂μ) : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * variance (S : Ω → ℝ) μ : ℝ) : ℂ) / 2))) := by
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp (hm.const_mul t)).mul_const
        Complex.I).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hv.const_mul (t ^ 2))).div_const 2))
  have hformula (Y : Lp ℝ 2 μ) :
      Complex.exp (((t * (∫ ω, Y ω ∂μ) : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * variance (Y : Ω → ℝ) μ : ℝ) : ℂ) / 2) =
      Complex.exp (((∫ ω, inner ℝ t (Y ω) ∂μ) : ℝ) * Complex.I -
        variance (fun ω ↦ inner ℝ t (Y ω)) μ / 2) := by
    simp only [Real.inner_apply, integral_const_mul, variance_const_mul]
  rw [hformula] at hexp
  exact tendsto_nhds_unique (tendsto_charFun_map X S hX t)
    (hexp.congr (fun n ↦ (hformula (X n)).trans ((hG n).charFun_map_eq t).symm))

/-- A centered actual L² variable has variance exactly its squared L² norm. -/
theorem variance_eq_norm_sq_of_mean_zero (S : Lp ℝ 2 μ)
    (hmean : (∫ ω, S ω ∂μ) = 0) : variance (S : Ω → ℝ) μ = ‖S‖ ^ 2 := by
  rw [variance_eq_norm_sq_sub_mean_sq, hmean, zero_pow (by norm_num : 2 ≠ 0), sub_zero]

/-- The exact centered Gaussian law of an actual L² variable, including zero
variance, uses its actual squared L² norm. -/
theorem map_eq_gaussianReal_of_mean_zero (S : Lp ℝ 2 μ)
    (hG : HasGaussianLaw (S : Ω → ℝ) μ) (hmean : (∫ ω, S ω ∂μ) = 0) :
    μ.map (S : Ω → ℝ) = gaussianReal 0 (‖S‖ ^ 2).toNNReal := by
  rw [hG.map_eq_gaussianReal, hmean, variance_eq_norm_sq_of_mean_zero S hmean]

end PAM.GaussianL2Closure
