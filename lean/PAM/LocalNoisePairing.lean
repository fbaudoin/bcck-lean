module

public import PAM.LocalIntegralVersion
public import PAM.CoordinateNoiseIntegral

/-!
# Actual local stochastic integral pairings

The existing linear isometry gives the bilinear Itô identity without a second
density argument. Product integrability precedes every expectation exchange.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.LocalNoisePairing

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Pairings of two local spatial fields are genuinely integrable on each finite horizon. -/
theorem integrableOn_inner (t : ℝ≥0) (f g : LocalStochasticIntegral.Target G N) :
    IntegrableOn (fun p : ℝ≥0 × Ω ↦ inner ℝ (f.val p) (g.val p))
      (Ioc 0 t ×ˢ univ) (HilbertStepEnergy.timeMeasure.prod μ) := by
  have hf := (memLp_indicator_iff_restrict
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet).mp
    (LocallyPredictableLp.memLp_horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f)
  have hg := (memLp_indicator_iff_restrict
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet).mp
    (LocallyPredictableLp.memLp_horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t g)
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hp hq
  rw [hp, hq]

/-- Unequal-time local Itô pairing, with the exact intersection of the time horizons. -/
theorem inner_atTime (t T : ℝ≥0) (f g : LocalStochasticIntegral.Target G N) :
    inner ℝ (LocalStochasticIntegral.atTime G N t f)
      (LocalStochasticIntegral.atTime G N T g) =
      ∫ p in Ioc 0 (min t T) ×ˢ univ, inner ℝ (f.val p) (g.val p)
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  change inner ℝ (FullPredictableIntegral.integral G N _)
    (FullPredictableIntegral.integral G N _) = _
  refine (LinearIsometry.inner_map_map (𝕜 := ℝ)
    (E := ElementaryPredictableLp.Target G N) (E' := Lp ℝ 2 μ)
    (FullPredictableIntegral.integral G N) _ _).trans ?_
  change inner ℝ (LocallyPredictableLp.horizon
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f).val
    (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ T g).val = _
  rw [L2.inner_def, ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards [LocallyPredictableLp.horizon_ae_eq
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f,
    LocallyPredictableLp.horizon_ae_eq
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ T g] with p hp hq
  rw [hp, hq]
  by_cases h0 : 0 < p.1 <;> by_cases ht : p.1 ≤ t <;> by_cases hT : p.1 ≤ T <;>
    simp_all

/-- The bilinear Itô identity in time/expectation form, justified by product integrability. -/
theorem inner_atTime_time (t T : ℝ≥0) (f g : LocalStochasticIntegral.Target G N) :
    inner ℝ (LocalStochasticIntegral.atTime G N t f)
      (LocalStochasticIntegral.atTime G N T g) =
      ∫ s in Ioc 0 (min t T), (∫ ω, inner ℝ (f.val (s, ω)) (g.val (s, ω)) ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  rw [inner_atTime]
  simpa only [Measure.restrict_univ] using setIntegral_prod
    (s := Ioc 0 (min t T)) (t := univ)
    (fun p : ℝ≥0 × Ω ↦ inner ℝ (f.val p) (g.val p))
    (integrableOn_inner G N (min t T) f g)

/-- Testing a local field against a coordinate vector is product integrable on every horizon. -/
theorem integrableOn_inner_vector (t : ℝ≥0) (f : LocalStochasticIntegral.Target G N) (z : V) :
    IntegrableOn (fun p : ℝ≥0 × Ω ↦
      inner ℝ (f.val p) (CoordinateNoiseIntegral.vector G N z))
      (Ioc 0 t ×ˢ univ) (HilbertStepEnergy.timeMeasure.prod μ) := by
  apply (L2.integrable_inner (𝕜 := ℝ)
    (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f).val
    (CoordinateNoiseIntegral.cutoff G N t z).val).integrableOn.congr
  filter_upwards [ae_restrict_of_ae (LocallyPredictableLp.horizon_ae_eq
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f),
    ae_restrict_of_ae (CoordinateNoiseIntegral.cutoff_ae_eq G N t z),
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp hq hmem
  rw [hp, hq, indicator_of_mem hmem, indicator_of_mem hmem]

/-- The terminal-noise product has a genuine expectation for every local integrand. -/
theorem integrable_mul_noise (t T : ℝ≥0) (f : LocalStochasticIntegral.Target G N) (z : V) :
    Integrable (fun ω ↦ LocalStochasticIntegral.atTime G N t f ω * N.W T z ω) μ := by
  apply (L2Pairing.integrable_mul (LocalStochasticIntegral.atTime G N t f)
    (FullPredictableIntegral.integral G N (CoordinateNoiseIntegral.cutoff G N T z))).congr
  filter_upwards [CoordinateNoiseIntegral.integral_cutoff_ae_eq G N T z] with ω hω
  rw [hω]

/-- The actual terminal-noise pairing, in product-measure form, at arbitrary times. -/
theorem integral_mul_noise_prod (t T : ℝ≥0) (f : LocalStochasticIntegral.Target G N) (z : V) :
    (∫ ω, LocalStochasticIntegral.atTime G N t f ω * N.W T z ω ∂μ) =
      ∫ p in Ioc 0 (min t T) ×ˢ univ,
        inner ℝ (f.val p) (CoordinateNoiseIntegral.vector G N z)
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  calc
    _ = inner ℝ (LocalStochasticIntegral.atTime G N t f)
        (FullPredictableIntegral.integral G N (CoordinateNoiseIntegral.cutoff G N T z)) := by
      rw [L2Pairing.inner_eq_integral_mul]
      apply integral_congr_ae
      filter_upwards [CoordinateNoiseIntegral.integral_cutoff_ae_eq G N T z] with ω hω
      rw [hω]
    _ = _ := by
      change inner ℝ (FullPredictableIntegral.integral G N _)
        (FullPredictableIntegral.integral G N _) = _
      refine (LinearIsometry.inner_map_map (𝕜 := ℝ)
        (E := ElementaryPredictableLp.Target G N) (E' := Lp ℝ 2 μ)
        (FullPredictableIntegral.integral G N) _ _).trans ?_
      change inner ℝ (LocallyPredictableLp.horizon
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f).val
        (CoordinateNoiseIntegral.cutoff G N T z).val = _
      rw [L2.inner_def, ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
      apply integral_congr_ae
      filter_upwards [LocallyPredictableLp.horizon_ae_eq
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f,
        CoordinateNoiseIntegral.cutoff_ae_eq G N T z] with p hp hq
      rw [hp, hq]
      by_cases h0 : 0 < p.1 <;> by_cases ht : p.1 ≤ t <;> by_cases hT : p.1 ≤ T <;>
        simp_all

/-- Expectation and time integration exchange legitimately in the minimum-time pairing formula. -/
theorem integral_mul_noise (t T : ℝ≥0) (f : LocalStochasticIntegral.Target G N) (z : V) :
    (∫ ω, LocalStochasticIntegral.atTime G N t f ω * N.W T z ω ∂μ) =
      ∫ s in Ioc 0 (min t T),
        (∫ ω, inner ℝ (f.val (s, ω)) (CoordinateNoiseIntegral.vector G N z) ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  rw [integral_mul_noise_prod]
  simpa only [Measure.restrict_univ] using setIntegral_prod
    (s := Ioc 0 (min t T)) (t := univ)
    (fun p : ℝ≥0 × Ω ↦ inner ℝ (f.val p) (CoordinateNoiseIntegral.vector G N z))
    (integrableOn_inner_vector G N (min t T) f z)

/-- At an earlier integration time the terminal noise is tested on the full integral horizon. -/
theorem integral_mul_noise_of_le {t T : ℝ≥0} (htT : t ≤ T)
    (f : LocalStochasticIntegral.Target G N) (z : V) :
    (∫ ω, LocalStochasticIntegral.atTime G N t f ω * N.W T z ω ∂μ) =
      ∫ s in Ioc 0 t,
        (∫ ω, inner ℝ (f.val (s, ω)) (CoordinateNoiseIntegral.vector G N z) ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
  simpa only [min_eq_left htT] using integral_mul_noise G N t T f z

/-- Replacing the stored local class by an actual product-a.e. field preserves integrability. -/
theorem integrableOn_inner_vector_of_ae_eq (t : ℝ≥0)
    (f : LocalStochasticIntegral.Target G N) (z : V)
    (u : ℝ≥0 × Ω → SpatialCovarianceHilbert.Hilbert
      (SpatialCovarianceHilbert.ofGraphNoise G N))
    (hu : f.val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] u) :
    IntegrableOn (fun p : ℝ≥0 × Ω ↦
      inner ℝ (u p) (CoordinateNoiseIntegral.vector G N z))
      (Ioc 0 t ×ˢ univ) (HilbertStepEnergy.timeMeasure.prod μ) := by
  apply (integrableOn_inner_vector G N t f z).congr
  filter_upwards [ae_restrict_of_ae hu] with p hp
  rw [hp]

/-- Actual-field terminal pairing. Only product-a.e. agreement with the class is needed. -/
theorem integral_mul_noise_of_ae_eq (t T : ℝ≥0)
    (f : LocalStochasticIntegral.Target G N) (z : V)
    (u : ℝ≥0 × Ω → SpatialCovarianceHilbert.Hilbert
      (SpatialCovarianceHilbert.ofGraphNoise G N))
    (hu : f.val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] u) :
    (∫ ω, LocalStochasticIntegral.atTime G N t f ω * N.W T z ω ∂μ) =
      ∫ s in Ioc 0 (min t T),
        (∫ ω, inner ℝ (u (s, ω)) (CoordinateNoiseIntegral.vector G N z) ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  rw [integral_mul_noise_prod]
  calc
    _ = ∫ p in Ioc 0 (min t T) ×ˢ univ,
        inner ℝ (u p) (CoordinateNoiseIntegral.vector G N z)
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
      apply setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ)
      filter_upwards [hu] with p hp _
      rw [hp]
    _ = _ := by
      simpa only [Measure.restrict_univ] using setIntegral_prod
        (s := Ioc 0 (min t T)) (t := univ)
        (fun p : ℝ≥0 × Ω ↦ inner ℝ (u p) (CoordinateNoiseIntegral.vector G N z))
        (integrableOn_inner_vector_of_ae_eq G N (min t T) f z u hu)

/-- The actual continuous martingale version has an integrable terminal-noise product. -/
theorem integrable_process_mul_noise (t T : ℝ≥0)
    (f : LocalStochasticIntegral.Target G N) (z : V) :
    Integrable (fun ω ↦ LocalIntegralVersion.process G N f t ω * N.W T z ω) μ := by
  apply (integrable_mul_noise G N t T f z).congr
  filter_upwards [LocalIntegralVersion.process_ae_eq G N f t] with ω hω
  rw [hω]

/-- The minimum-time formula also holds for the constructed continuous process. -/
theorem integral_process_mul_noise (t T : ℝ≥0)
    (f : LocalStochasticIntegral.Target G N) (z : V) :
    (∫ ω, LocalIntegralVersion.process G N f t ω * N.W T z ω ∂μ) =
      ∫ s in Ioc 0 (min t T),
        (∫ ω, inner ℝ (f.val (s, ω)) (CoordinateNoiseIntegral.vector G N z) ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
  calc
    _ = ∫ ω, LocalStochasticIntegral.atTime G N t f ω * N.W T z ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [LocalIntegralVersion.process_ae_eq G N f t] with ω hω
      rw [hω]
    _ = _ := integral_mul_noise G N t T f z

end PAM.LocalNoisePairing
