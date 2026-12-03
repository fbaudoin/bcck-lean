module

public import PAM.StochasticConvolutionPairing

/-!
# Orthogonality of the constructed Picard terms

Orthogonality is proved from the actual bilinear Itô identity and centering,
not assumed as a chaos-identification premise. The result permits unequal
terminal times, vertices, initial profiles and real intensities.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace PAM.PicardConstruction

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (β γ L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)

/-- Each positive-order constructed Picard term is centered. -/
theorem term_succ_mean_zero (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    (∫ ω, (term G N β L hL hd f (n + 1)).sectionLp t x ω ∂μ) = 0 := by
  rw [term, convolutionField_sectionLp]
  exact BoundedStochasticConvolution.convolution_mean_zero G N _ β t x L hL hd

/-- The deterministic heat term is orthogonal to every positive Picard term. -/
theorem inner_heatTerm_term_succ (f g : G.Bounded) (n : ℕ)
    (t T : ℝ≥0) (x z : V) :
    inner ℝ (MildSolution.heatTerm G N f t x)
      ((term G N γ L hL hd g (n + 1)).sectionLp T z) = 0 := by
  rw [L2Pairing.inner_eq_integral_mul]
  have he : (fun ω ↦ MildSolution.heatTerm G N f t x ω *
      (term G N γ L hL hd g (n + 1)).sectionLp T z ω) =ᵐ[μ]
      (fun ω ↦ (G.boundedHeatOperator t f x).re *
        (term G N γ L hL hd g (n + 1)).sectionLp T z ω) := by
    filter_upwards [MildSolution.heatTerm_ae_eq G N f t x] with ω hω
    rw [hω]
  rw [integral_congr_ae he, integral_const_mul, term_succ_mean_zero, mul_zero]

/-- Unequal-order actual Picard terms are orthogonal, even at unequal points and times. -/
theorem inner_term_eq_zero (f g : G.Bounded) (n m : ℕ) (hnm : n ≠ m)
    (t T : ℝ≥0) (x z : V) :
    inner ℝ ((term G N β L hL hd f n).sectionLp t x)
      ((term G N γ L hL hd g m).sectionLp T z) = 0 := by
  induction n generalizing m t T x z with
  | zero =>
    cases m with
    | zero => exact (hnm rfl).elim
    | succ m =>
      rw [term, MildSolution.heatField_sectionLp]
      exact inner_heatTerm_term_succ G N γ L hL hd f g m t T x z
  | succ n ih =>
    cases m with
    | zero =>
      change inner ℝ ((term G N β L hL hd f (n + 1)).sectionLp t x)
        ((MildSolution.heatField G N g).sectionLp T z) = 0
      rw [MildSolution.heatField_sectionLp, real_inner_comm]
      exact inner_heatTerm_term_succ G N β L hL hd g f n T t z x
    | succ m =>
      change inner ℝ ((convolutionField G N β L hL hd (term G N β L hL hd f n)).sectionLp t x)
        ((convolutionField G N γ L hL hd (term G N γ L hL hd g m)).sectionLp T z) = 0
      rw [convolutionField_sectionLp, convolutionField_sectionLp]
      apply BoundedStochasticConvolution.inner_convolution_zero G N _ _ β γ L hL hd
      intro s y w
      exact ih m (fun h ↦ hnm (congrArg Nat.succ h)) s s y w

end PAM.PicardConstruction
