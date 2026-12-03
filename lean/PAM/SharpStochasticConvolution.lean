module

public import PAM.FiniteStochasticEnergy
public import PAM.BoundedStochasticConvolution

/-!
# Sharp energy of the actual unconditional stochastic convolution

The finite stochastic-energy estimate passes through the proved net over all
finite vertex subsets. Its constant is the original covariance diagonal bound.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace PAM.BoundedStochasticConvolution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The constructed unconditional spatial convolution has the sharp Itô energy
bound, without a heat-kernel time-comparison loss. -/
theorem norm_convolution_sq_le_sharp (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x : V) (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L)
    (B : ℝ≥0 → ℝ) (hB : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hBi : IntegrableOn B (Ioc 0 t) HilbertStepEnergy.timeMeasure)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, (∫ ω, (u.value s y ω) ^ 2 ∂μ) ≤ B s) :
    ‖convolution G N u β t x‖ ^ 2 ≤
      β ^ 2 * L * ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure := by
  have ht := (hasSum_component G N u β t x L hL hdiag).norm.pow 2
  apply le_of_tendsto ht
  exact Filter.Eventually.of_forall (fun F ↦
    FiniteStochasticEnergy.finite_component_sum_norm_sq_le G N u F β t x L
      hL hdiag B hB hBi hbound)

/-- The exact sharp convolution constant is the real value of the proved finite
extended covariance supremum. -/
theorem norm_convolution_sq_le_diagonalBound (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x : V) (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (B : ℝ≥0 → ℝ) (hB : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hBi : IntegrableOn B (Ioc 0 t) HilbertStepEnergy.timeMeasure)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, (∫ ω, (u.value s y ω) ^ 2 ∂μ) ≤ B s) :
    ‖convolution G N u β t x‖ ^ 2 ≤
      β ^ 2 * (Covariance.diagonalBound N.covariance).toReal *
        ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure :=
  norm_convolution_sq_le_sharp G N u β t x _
    Covariance.toReal_diagonalBound_nonneg
    (Covariance.diag_le_toReal_diagonalBound hfin) B hB hBi hbound

end PAM.BoundedStochasticConvolution
