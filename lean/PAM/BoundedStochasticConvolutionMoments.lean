module

public import PAM.BoundedStochasticConvolution

/-!
# Centering and deterministic orthogonality of the actual convolution

The stochastic spatial sum is centered by continuity of expectation through
its proved unconditional L² sum. Its cross term with the deterministic heat
profile therefore vanishes, also for signed initial data.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace PAM.BoundedStochasticConvolution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The constructed unconditional spatial stochastic convolution is centered. -/
theorem convolution_mean_zero (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x : V)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L) :
    (∫ ω, convolution G N u β t x ω ∂μ) = 0 := by
  have := N.gaussian.isProbabilityMeasure
  exact L2StochasticLimit.integral_eq_zero_of_hasSum
    (u.component G β t x) (convolution G N u β t x)
    (hasSum_component G N u β t x L hL hdiag) (u.component_mean_zero G β t x)

/-- A deterministic heat profile is orthogonal to the actual centered convolution. -/
theorem inner_heatTerm_convolution (f : G.Bounded) (u : MildSolution.Field N)
    (β : ℝ) (t : ℝ≥0) (x : V) (L : ℝ) (hL : 0 ≤ L)
    (hdiag : ∀ y, N.covariance y y ≤ L) :
    inner ℝ (MildSolution.heatTerm G N f t x) (convolution G N u β t x) = 0 := by
  rw [L2Pairing.inner_eq_integral_mul]
  have he : (fun ω ↦ MildSolution.heatTerm G N f t x ω * convolution G N u β t x ω) =ᵐ[μ]
      (fun ω ↦ (G.boundedHeatOperator t f x).re * convolution G N u β t x ω) := by
    filter_upwards [MildSolution.heatTerm_ae_eq G N f t x] with ω hω
    rw [hω]
  rw [integral_congr_ae he, integral_const_mul,
    convolution_mean_zero G N u β t x L hL hdiag, mul_zero]

omit [μ.IsComplete] in
/-- The deterministic real heat term has its exact physical second moment. -/
theorem norm_heatTerm_sq (f : G.Bounded) (t : ℝ≥0) (x : V) :
    ‖MildSolution.heatTerm G N f t x‖ ^ 2 = (G.boundedHeatOperator t f x).re ^ 2 := by
  have := N.gaussian.isProbabilityMeasure
  rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ _ : Ω, (G.boundedHeatOperator t f x).re ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [MildSolution.heatTerm_ae_eq G N f t x] with ω hω
      rw [hω, pow_two]
    _ = _ := by simp

omit [μ.IsComplete] in
/-- The deterministic real heat second moment is bounded by the original supremum norm. -/
theorem norm_heatTerm_sq_le (f : G.Bounded) (t : ℝ≥0) (x : V) :
    ‖MildSolution.heatTerm G N f t x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_heatTerm_sq]
  have h := (Complex.abs_re_le_norm (G.boundedHeatOperator t f x)).trans
    (G.norm_boundedHeatOperator_apply_apply_le t f x)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Exact separation of the deterministic heat energy and stochastic convolution energy. -/
theorem norm_heatTerm_add_convolution_sq (f : G.Bounded) (u : MildSolution.Field N)
    (β : ℝ) (t : ℝ≥0) (x : V) (L : ℝ) (hL : 0 ≤ L)
    (hdiag : ∀ y, N.covariance y y ≤ L) :
    ‖MildSolution.heatTerm G N f t x + convolution G N u β t x‖ ^ 2 =
      (G.boundedHeatOperator t f x).re ^ 2 + ‖convolution G N u β t x‖ ^ 2 := by
  rw [norm_add_sq_real, inner_heatTerm_convolution G N f u β t x L hL hdiag,
    mul_zero, add_zero, norm_heatTerm_sq]

end PAM.BoundedStochasticConvolution
