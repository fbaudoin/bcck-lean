module

public import PAM.SpatialNoiseFiltration

/-!
# A finite spatial Itô isometry on one time interval

The coefficients are arbitrary L² random variables measurable in the completed
spatial past. Joint increment independence is derived from the full Gaussian
law. This is the one-interval construction stage; refinement, independence of
presentation, and the full predictable integral are separate obligations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PAM.ElementaryItoIsometry

variable {Ω V ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]

/-- The exact one-interval finite spatial Itô isometry. Physical deterministic
weights may be included in the coefficients. No bound on the coefficients or
on the spatial covariance kernel is assumed. -/
theorem same_interval_isometry (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    {a b : ℝ≥0} (hab : a ≤ b) (F : Finset ι) (y : ι → V) (H : ι → Ω → ℝ)
    (hHm : ∀ i ∈ F, Measurable[SpatialNoiseFiltration.completedNatural W hWm μ a] (H i))
    (hH : ∀ i ∈ F, MemLp (H i) 2 μ) :
    (∫ ω, (SimpleStochasticIntegral.sumIntegral F H
      (fun i ω ↦ W b (y i) ω - W a (y i) ω) ω)^2 ∂μ) =
      ((b : ℝ) - a) * ∑ i ∈ F, ∑ j ∈ F, Λ (y i) (y j) *
        (∫ ω, H i ω * H j ω ∂μ) := by
  classical
  have := hG.isProbabilityMeasure
  let D : ι → Ω → ℝ := fun i ω ↦ W b (y i) ω - W a (y i) ω
  have hD i : MemLp (D i) 2 μ :=
    (hG.hasGaussianLaw_eval (b, y i)).memLp_two.sub
      (hG.hasGaussianLaw_eval (a, y i)).memLp_two
  have hind i j := SpatialNoiseFiltration.indep_completedNatural_pair W Λ hWm hG
    hcenter hmoment hab hab (y i) (y j)
  have hprod i (hi : i ∈ F) : MemLp (fun ω ↦ H i ω * D i ω) 2 μ := by
    have hp := SimpleStochasticIntegral.indepFun_of_past (hind i i) (hHm i hi)
    exact IndependentL2.memLp_mul (hp.comp measurable_id measurable_fst) (hH i hi) (hD i)
  have hpair i (hi : i ∈ F) j (hj : j ∈ F) :
      (∫ ω, (H i ω * D i ω) * (H j ω * D j ω) ∂μ) =
        ((b : ℝ) - a) * Λ (y i) (y j) * (∫ ω, H i ω * H j ω ∂μ) := by
    have hp := SimpleStochasticIntegral.indepFun_of_past (hind i j)
      ((hHm i hi).mul (hHm j hj))
    have hf := IndependentL2.integrable_triple_and_integral_eq hp
      ((hH i hi).integrable_mul (hH j hj)) (hD i) (hD j)
    have hinc : (∫ ω, D i ω * D j ω ∂μ) = ((b : ℝ) - a) * Λ (y i) (y j) := by
      rw [SimpleStochasticIntegral.increment_cross_of_raw_moments
        (W a (y i)) (W b (y i)) (W a (y j)) (W b (y j))
        (hG.hasGaussianLaw_eval (a, y i)).memLp_two
        (hG.hasGaussianLaw_eval (b, y i)).memLp_two
        (hG.hasGaussianLaw_eval (a, y j)).memLp_two
        (hG.hasGaussianLaw_eval (b, y j)).memLp_two]
      simp only [hmoment, min_self, min_eq_left (show (a : ℝ) ≤ b from hab),
        min_eq_right (show (a : ℝ) ≤ b from hab)]
      ring
    calc
      (∫ ω, (H i ω * D i ω) * (H j ω * D j ω) ∂μ) =
          ∫ ω, (H i ω * H j ω) * (D i ω * D j ω) ∂μ := by
        congr 1
        funext ω
        ring
      _ = (∫ ω, H i ω * H j ω ∂μ) * ∫ ω, D i ω * D j ω ∂μ := hf.2
      _ = _ := by rw [hinc]; ring
  have hint i hi j hj :
      Integrable (fun ω ↦ (H i ω * D i ω) * (H j ω * D j ω)) μ :=
    (hprod i hi).integrable_mul (hprod j hj)
  have hpoint ω : (SimpleStochasticIntegral.sumIntegral F H D ω)^2 =
      ∑ i ∈ F, ∑ j ∈ F, (H i ω * D i ω) * (H j ω * D j ω) := by
    simp only [SimpleStochasticIntegral.sumIntegral, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  change (∫ ω, (SimpleStochasticIntegral.sumIntegral F H D ω)^2 ∂μ) = _
  simp_rw [hpoint]
  rw [integral_finsetSum F (fun i hi ↦ integrable_finsetSum F (fun j hj ↦ hint i hi j hj))]
  calc
    _ = ∑ i ∈ F, ∑ j ∈ F,
        ((b : ℝ) - a) * Λ (y i) (y j) * (∫ ω, H i ω * H j ω ∂μ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum F (fun j hj ↦ hint i hi j hj)]
      exact Finset.sum_congr rfl (fun j hj ↦ hpair i hi j hj)
    _ = _ := by simp only [Finset.mul_sum, mul_assoc]

end PAM.ElementaryItoIsometry
