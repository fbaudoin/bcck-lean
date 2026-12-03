module

public import PAM.PredictableScalarMultiplier
public import PAM.LocalNoisePairing
public import PAM.HeatKernelDuhamel

/-!
# Actual single-site stochastic component pairings

A scalar coefficient at site `y` multiplies the spatial vector `δ_y / μ_y`.
The original transition-mass heat kernel already contains its full target mass.
The component formula uses the actual scalar mean; no mild-solution mean
identification or spatial stochastic-sum convergence is assumed or inferred.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.SingleSiteStochasticIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (u : ℝ≥0 → Ω → ℝ)
  (hu : IsStronglyPredictable (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) u)
  (hlocal : ∀ t : ℝ≥0, MemLp ((Ioc 0 t ×ˢ univ).indicator (Function.uncurry u)) 2
    (HilbertStepEnergy.timeMeasure.prod μ))

/-- The actual single-site spatial integrand, with the inverse physical mass. -/
def field (y : V) : LocalStochasticIntegral.Target G N :=
  PredictableScalarMultiplier.tensor
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) u hu hlocal
      (CoordinateNoiseIntegral.vector G N y)

/-- The spatial integrand retains the supplied scalar process product a.e. -/
theorem field_ae_eq (y : V) :
    (field G N u hu hlocal y).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p : ℝ≥0 × Ω ↦ u p.1 p.2 • CoordinateNoiseIntegral.vector G N y) :=
  PredictableScalarMultiplier.tensor_ae_eq _ _ _ _ _

/-- The actual integral of the scalar coefficient against the original site noise. -/
def integral (t : ℝ≥0) (y : V) : Lp ℝ 2 μ :=
  LocalStochasticIntegral.atTime G N t (field G N u hu hlocal y)

include N hlocal in
omit [μ.IsComplete] in
/-- Scalar L² energy gives actual product L¹ integrability on each finite horizon,
even when the spatial covariance of this site vanishes. -/
theorem integrableOn_coefficient (t : ℝ≥0) :
    IntegrableOn (Function.uncurry u) (Ioc 0 t ×ˢ univ)
      (HilbertStepEnergy.timeMeasure.prod μ) := by
  have := N.gaussian.isProbabilityMeasure
  have : IsFiniteMeasure ((HilbertStepEnergy.timeMeasure.prod μ).restrict
      (Ioc 0 t ×ˢ (univ : Set Ω))) := isFiniteMeasure_restrict.mpr (by
    rw [Measure.prod_prod, measure_univ, mul_one, HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top)
  exact ((memLp_indicator_iff_restrict
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet).mp
      (hlocal t)).integrable (by norm_num)

/-- The terminal-noise product of the single-site integral is genuinely integrable. -/
theorem integrable_mul_noise (t T : ℝ≥0) (y z : V) :
    Integrable (fun ω ↦ integral G N u hu hlocal t y ω * N.W T z ω) μ :=
  LocalNoisePairing.integrable_mul_noise G N t T (field G N u hu hlocal y) z

/-- Single-site pairing with arbitrary locally L² predictable scalar coefficients.
The full graph masses cancel exactly once in the coordinate vectors. -/
theorem integral_mul_noise (t T : ℝ≥0) (y z : V) :
    (∫ ω, integral G N u hu hlocal t y ω * N.W T z ω ∂μ) =
      N.covariance y z * ∫ s in Ioc 0 (min t T), (∫ ω, u s ω ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
  change (∫ ω, LocalStochasticIntegral.atTime G N t (field G N u hu hlocal y) ω *
    N.W T z ω ∂μ) = _
  rw [LocalNoisePairing.integral_mul_noise_of_ae_eq G N t T
    (field G N u hu hlocal y) z _ (field_ae_eq G N u hu hlocal y)]
  dsimp only
  have hpoint (s : ℝ≥0) (ω : Ω) :
      inner ℝ (u s ω • CoordinateNoiseIntegral.vector G N y)
        (CoordinateNoiseIntegral.vector G N z) = u s ω * N.covariance y z :=
    (real_inner_smul_left (CoordinateNoiseIntegral.vector G N y)
      (CoordinateNoiseIntegral.vector G N z) (u s ω)).trans
        (congrArg (u s ω * ·) (CoordinateNoiseIntegral.inner_vector_vector G N y z))
  simp_rw [hpoint, integral_mul_const]
  exact mul_comm _ _

/-- The ordered-time single-site component formula. -/
theorem integral_mul_noise_of_le {t T : ℝ≥0} (htT : t ≤ T) (y z : V) :
    (∫ ω, integral G N u hu hlocal t y ω * N.W T z ω ∂μ) =
      N.covariance y z * ∫ s in Ioc 0 t, (∫ ω, u s ω ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
  simpa only [min_eq_left htT] using integral_mul_noise G N u hu hlocal t T y z

/-- The single-site stochastic integral is centered. -/
theorem integral_mean_zero (t : ℝ≥0) (y : V) :
    (∫ ω, integral G N u hu hlocal t y ω ∂μ) = 0 :=
  LocalStochasticIntegral.atTime_mean_zero G N t _

/-- The scalar second-moment integral has precisely the original covariance
diagonal as its factor; no positive-variance assumption is used. -/
theorem norm_integral_sq (t : ℝ≥0) (y : V) :
    ‖integral G N u hu hlocal t y‖ ^ 2 =
      N.covariance y y * ∫ p in Ioc 0 t ×ˢ univ, ‖u p.1 p.2‖ ^ 2
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  rw [integral, LocalStochasticIntegral.atTime_norm_sq]
  calc
    _ = ∫ p in Ioc 0 t ×ˢ univ,
        ‖u p.1 p.2 • CoordinateNoiseIntegral.vector G N y‖ ^ 2
          ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
      apply setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ)
      filter_upwards [field_ae_eq G N u hu hlocal y] with p hp _
      rw [hp]
    _ = _ := by
      simp_rw [norm_smul, mul_pow, CoordinateNoiseIntegral.norm_vector_sq]
      rw [integral_mul_const, mul_comm]

/-- Covariance-null site directions give the zero actual stochastic L² integral. -/
theorem integral_eq_zero_of_covariance_zero (t : ℝ≥0) (y : V)
    (hy : N.covariance y y = 0) : integral G N u hu hlocal t y = 0 := by
  have h := norm_integral_sq G N u hu hlocal t y
  rw [hy, zero_mul, sq_eq_zero_iff, norm_eq_zero] at h
  exact h

/-- The single-site integral depends on the product-a.e. scalar coefficient class. -/
theorem integral_congr_ae (v : ℝ≥0 → Ω → ℝ)
    (hv : IsStronglyPredictable
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) v)
    (hvlocal : ∀ t : ℝ≥0, MemLp ((Ioc 0 t ×ˢ univ).indicator (Function.uncurry v)) 2
      (HilbertStepEnergy.timeMeasure.prod μ))
    (huv : Function.uncurry u =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] Function.uncurry v)
    (t : ℝ≥0) (y : V) :
    integral G N u hu hlocal t y = integral G N v hv hvlocal t y := by
  apply congrArg (LocalStochasticIntegral.atTime G N t)
  apply LocallyPredictableLp.ext_ae
  filter_upwards [field_ae_eq G N u hu hlocal y, field_ae_eq G N v hv hvlocal y, huv]
    with p hp hq huv'
  exact hp.trans ((congrArg (· • CoordinateNoiseIntegral.vector G N y) huv').trans hq.symm)

include N hlocal in
omit [μ.IsComplete] in
/-- Expectation sections exist almost everywhere on each deterministic horizon. -/
theorem integrable_coefficient_ae (t : ℝ≥0) :
    ∀ᵐ s ∂HilbertStepEnergy.timeMeasure.restrict (Ioc 0 t), Integrable (u s) μ := by
  have := N.gaussian.isProbabilityMeasure
  have h := integrableOn_coefficient N u hlocal t
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h.prod_right_ae

include N hlocal in
omit [μ.IsComplete] in
/-- The coefficient mean is genuinely time integrable, even for zero covariance. -/
theorem integrableOn_mean (t : ℝ≥0) :
    IntegrableOn (fun s ↦ ∫ ω, u s ω ∂μ) (Ioc 0 t) HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  have h := integrableOn_coefficient N u hlocal t
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h.integral_prod_left

include N hlocal in
omit [μ.IsComplete] in
/-- Fubini for the actual scalar coefficient, established from local L² energy. -/
theorem integral_coefficient_prod (t : ℝ≥0) :
    (∫ p in Ioc 0 t ×ˢ univ, u p.1 p.2 ∂(HilbertStepEnergy.timeMeasure.prod μ)) =
      ∫ s in Ioc 0 t, (∫ ω, u s ω ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  simpa only [Measure.restrict_univ] using setIntegral_prod
    (s := Ioc 0 t) (t := univ) (fun p : ℝ≥0 × Ω ↦ u p.1 p.2)
    (integrableOn_coefficient N u hlocal t)

/-- The manuscript's transition-mass multiplier, using its all-real continuous
extension outside the tested stochastic integration horizon. -/
def heatMultiplier (β : ℝ) (t : ℝ≥0) (x y : V) (s : ℝ≥0) : ℝ :=
  β * G.heatTransitionKernel ((t : ℝ) - s) x y

/-- Each fixed terminal-time heat multiplier is continuous in integration time. -/
theorem continuous_heatMultiplier (β : ℝ) (t : ℝ≥0) (x y : V) :
    Continuous (heatMultiplier G β t x y) :=
  continuous_const.mul ((G.continuous_heatTransitionKernel x y).comp
    (continuous_const.sub NNReal.continuous_coe))

include hu in
/-- Multiplying by the terminal-time heat row preserves actual predictability. -/
theorem stronglyPredictable_heatCoefficient (β : ℝ) (t : ℝ≥0) (x y : V) :
    IsStronglyPredictable (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (fun s ω ↦ heatMultiplier G β t x y s * u s ω) :=
  PredictableScalarMultiplier.stronglyPredictable_mul _
    (continuous_heatMultiplier G β t x y) hu

include hu hlocal in
/-- The heat coefficient has finite scalar L² energy on every finite horizon;
compact time bounds suffice and no uniform random coefficient bound is imposed. -/
theorem memLp_heatCoefficient (β : ℝ) (t : ℝ≥0) (x y : V) (R : ℝ≥0) :
    MemLp ((Ioc 0 R ×ˢ univ).indicator
      (fun p : ℝ≥0 × Ω ↦ heatMultiplier G β t x y p.1 * u p.1 p.2)) 2
        (HilbertStepEnergy.timeMeasure.prod μ) :=
  PredictableScalarMultiplier.memLp_horizon_mul _
    (continuous_heatMultiplier G β t x y) u hu hlocal R

/-- The actual manuscript component `∫₀ᵗ β π_(t-s)(x,y) u(s) dW_s(y)`. -/
def component (β : ℝ) (t : ℝ≥0) (x y : V) : Lp ℝ 2 μ :=
  integral G N (fun s ω ↦ heatMultiplier G β t x y s * u s ω)
    (stronglyPredictable_heatCoefficient G N u hu β t x y)
    (memLp_heatCoefficient G N u hu hlocal β t x y) t y

/-- Genuine terminal-noise product integrability for each actual heat component. -/
theorem integrable_component_mul_noise (β : ℝ) (t T : ℝ≥0) (x y z : V) :
    Integrable (fun ω ↦ component G N u hu hlocal β t x y ω * N.W T z ω) μ :=
  integrable_mul_noise G N _ _ _ t T y z

/-- The manuscript single-component formula at arbitrary terminal-noise time,
initially in terms of the actual mean `E[u]`. The transition-mass kernel already
contains the only target mass. -/
theorem component_mul_noise (β : ℝ) (t T : ℝ≥0) (x y z : V) :
    (∫ ω, component G N u hu hlocal β t x y ω * N.W T z ω ∂μ) =
      β * N.covariance y z * ∫ s in Ioc 0 (min t T),
        G.heatTransitionKernel ((t : ℝ) - s) x y * (∫ ω, u s ω ∂μ)
          ∂HilbertStepEnergy.timeMeasure := by
  refine (integral_mul_noise G N (fun s ω ↦ heatMultiplier G β t x y s * u s ω)
    (stronglyPredictable_heatCoefficient G N u hu β t x y)
    (memLp_heatCoefficient G N u hu hlocal β t x y) t T y z).trans ?_
  simp_rw [heatMultiplier, integral_const_mul, mul_assoc]
  rw [integral_const_mul]
  ring

/-- Testing at or after the component time gives the manuscript's full time interval. -/
theorem component_mul_noise_of_le (β : ℝ) {t T : ℝ≥0} (htT : t ≤ T) (x y z : V) :
    (∫ ω, component G N u hu hlocal β t x y ω * N.W T z ω ∂μ) =
      β * N.covariance y z * ∫ s in Ioc 0 t,
        G.heatTransitionKernel ((t : ℝ) - s) x y * (∫ ω, u s ω ∂μ)
          ∂HilbertStepEnergy.timeMeasure := by
  simpa only [min_eq_left htT] using component_mul_noise G N u hu hlocal β t T x y z

/-- Each fixed-terminal heat component is centered. This alone does not identify
the mean of a purported stochastic mild solution. -/
theorem component_mean_zero (β : ℝ) (t : ℝ≥0) (x y : V) :
    (∫ ω, component G N u hu hlocal β t x y ω ∂μ) = 0 :=
  integral_mean_zero G N _ _ _ t y

include hu hlocal in
/-- The original heat coefficient has actual product L¹ integrability before
expectation is exchanged with time integration. -/
theorem integrableOn_heatCoefficient (β : ℝ) (t R : ℝ≥0) (x y : V) :
    IntegrableOn (fun p : ℝ≥0 × Ω ↦ heatMultiplier G β t x y p.1 * u p.1 p.2)
      (Ioc 0 R ×ˢ univ) (HilbertStepEnergy.timeMeasure.prod μ) :=
  integrableOn_coefficient N (fun s ω ↦ heatMultiplier G β t x y s * u s ω)
    (memLp_heatCoefficient G N u hu hlocal β t x y) R

include hu hlocal in
/-- The heat kernel times the actual scalar mean is time integrable independently
of the value of β or the covariance entry, including their zero cases. -/
theorem integrableOn_heatMean (t R : ℝ≥0) (x y : V) :
    IntegrableOn (fun s : ℝ≥0 ↦ G.heatTransitionKernel ((t : ℝ) - s) x y *
      (∫ ω, u s ω ∂μ)) (Ioc 0 R) HilbertStepEnergy.timeMeasure := by
  have h := integrableOn_mean N
    (fun s ω ↦ heatMultiplier G 1 t x y s * u s ω)
    (memLp_heatCoefficient G N u hu hlocal 1 t x y) R
  simpa only [heatMultiplier, one_mul, integral_const_mul] using h

end PAM.SingleSiteStochasticIntegral
