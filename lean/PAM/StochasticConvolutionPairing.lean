module

public import PAM.PicardConstruction
public import PAM.LocalNoisePairing
public import PAM.BoundedStochasticConvolutionMoments

/-!
# Bilinear pairings and orthogonality of actual stochastic convolutions

All pairings are derived from the constructed local Itô isometry. Spatial sums
are the unconditional finite-subset limits; signed covariance is retained.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace PAM.BoundedStochasticConvolution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The unequal-time component pairing uses the original covariance and transition masses. -/
theorem inner_component (u v : MildSolution.Field N) (β γ : ℝ)
    (t T : ℝ≥0) (x z y w : V) :
    inner ℝ (u.component G β t x y) (v.component G γ T z w) =
      ∫ s in Ioc 0 (min t T),
        (β * G.heatTransitionKernel ((t : ℝ) - s) x y) *
          (γ * G.heatTransitionKernel ((T : ℝ) - s) z w) * N.covariance y w *
          inner ℝ (u.sectionLp s y) (v.sectionLp s w)
        ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  change inner ℝ (LocalStochasticIntegral.atTime G N t (u.heatIntegrand G β t x y))
    (LocalStochasticIntegral.atTime G N T (v.heatIntegrand G γ T z w)) = _
  rw [LocalNoisePairing.inner_atTime_time]
  have hu := Measure.ae_ae_of_ae_prod (u.heatIntegrand_ae_eq G β t x y)
  have hv := Measure.ae_ae_of_ae_prod (v.heatIntegrand_ae_eq G γ T z w)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hu, ae_restrict_of_ae hv] with s hu hv
  rw [L2Pairing.inner_eq_integral_mul]
  have hrep : (fun ω ↦ inner ℝ ((u.heatIntegrand G β t x y).val (s, ω))
      ((v.heatIntegrand G γ T z w).val (s, ω))) =ᵐ[μ]
      (fun ω ↦ (β * G.heatTransitionKernel ((t : ℝ) - s) x y) *
        (γ * G.heatTransitionKernel ((T : ℝ) - s) z w) * N.covariance y w *
          (u.sectionLp s y ω * v.sectionLp s w ω)) := by
    filter_upwards [hu, hv, u.sectionLp_ae_eq s y, v.sectionLp_ae_eq s w]
      with ω hu hv hup hvp
    rw [hu, hv, hup, hvp]
    rw [real_inner_smul_left (CoordinateNoiseIntegral.vector G N y)
      ((SingleSiteStochasticIntegral.heatMultiplier G γ T z w s * v.value s w ω) •
        CoordinateNoiseIntegral.vector G N w)
      (SingleSiteStochasticIntegral.heatMultiplier G β t x y s * u.value s y ω),
      real_inner_smul_right (CoordinateNoiseIntegral.vector G N y)
        (CoordinateNoiseIntegral.vector G N w)
        (SingleSiteStochasticIntegral.heatMultiplier G γ T z w s * v.value s w ω),
      CoordinateNoiseIntegral.inner_vector_vector]
    simp only [SingleSiteStochasticIntegral.heatMultiplier]
    ring
  rw [integral_congr_ae hrep, integral_const_mul]

/-- Same-time coefficient orthogonality implies orthogonality of unequal-time components. -/
theorem inner_component_zero (u v : MildSolution.Field N) (β γ : ℝ)
    (horth : ∀ s y w, inner ℝ (u.sectionLp s y) (v.sectionLp s w) = 0)
    (t T : ℝ≥0) (x z y w : V) :
    inner ℝ (u.component G β t x y) (v.component G γ T z w) = 0 := by
  rw [inner_component]
  simp only [horth, mul_zero, integral_zero]

/-- The actual unconditional convolution preserves coefficient orthogonality. -/
theorem inner_convolution_zero (u v : MildSolution.Field N) (β γ L : ℝ)
    (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (horth : ∀ s y w, inner ℝ (u.sectionLp s y) (v.sectionLp s w) = 0)
    (t T : ℝ≥0) (x z : V) :
    inner ℝ (convolution G N u β t x) (convolution G N v γ T z) = 0 := by
  have hu := (innerSL ℝ (convolution G N v γ T z)).hasSum
    (hasSum_component G N u β t x L hL hd)
  have hc : ∀ y, inner ℝ (convolution G N v γ T z) (u.component G β t x y) = 0 := by
    intro y
    have hv := (innerSL ℝ (u.component G β t x y)).hasSum
      (hasSum_component G N v γ T z L hL hd)
    have hz : HasSum (fun _ : V ↦ (0 : ℝ)) 0 := hasSum_zero
    have he : (fun w ↦ inner ℝ (u.component G β t x y) (v.component G γ T z w)) =
        (fun _ : V ↦ (0 : ℝ)) := by
      funext w
      exact inner_component_zero G N u v β γ horth t T x z y w
    simp only [innerSL_apply_apply] at hv
    rw [he] at hv
    rw [real_inner_comm]
    exact hv.unique hz
  simp only [innerSL_apply_apply, hc] at hu
  rw [real_inner_comm]
  exact hu.unique hasSum_zero

end PAM.BoundedStochasticConvolution
