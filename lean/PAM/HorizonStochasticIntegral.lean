module

public import PAM.FullPredictableIntegral
public import PAM.PredictableRestriction
public import PAM.HorizonContinuity

/-!
# Finite-horizon stochastic integrals

The stochastic integral at time t is the existing full predictable integral
applied to restriction to `(0,t]`. All integrands remain product-a.e. classes
in the original spatial covariance Hilbert geometry.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.HorizonStochasticIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Finite-horizon restriction on the original completed elementary domain. -/
def completedRestriction (t : ℝ≥0) :
    IntrinsicSimpleIntegral.Completed N →L[ℝ] IntrinsicSimpleIntegral.Completed N :=
  (FullPredictableIntegral.equiv G N).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((PredictableRestriction.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t).comp
        (FullPredictableIntegral.equiv G N).toLinearIsometry.toContinuousLinearMap)

/-- Restriction is compatible with the original spatial realization. -/
theorem completed_restriction (t : ℝ≥0) (h : IntrinsicSimpleIntegral.Completed N) :
    ElementaryPredictableLp.completed G N (completedRestriction G N t h) =
      PredictableRestriction.horizon
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t
        (ElementaryPredictableLp.completed G N h) :=
  FullPredictableIntegral.completed_equiv_symm G N _

/-- Completed-domain restriction preserves the original norm bound. -/
theorem norm_completedRestriction_le (t : ℝ≥0) (h : IntrinsicSimpleIntegral.Completed N) :
    ‖completedRestriction G N t h‖ ≤ ‖h‖ := by
  rw [← ElementaryPredictableLp.norm_completed G N, completed_restriction]
  exact (PredictableRestriction.norm_horizon_le _ μ t _).trans_eq
    (ElementaryPredictableLp.norm_completed G N h)

/-- Restriction of the original completed domain vanishes at time zero. -/
theorem completedRestriction_zero (h : IntrinsicSimpleIntegral.Completed N) :
    completedRestriction G N 0 h = 0 := by
  apply (ElementaryPredictableLp.completed G N).injective
  rw [completed_restriction, PredictableRestriction.horizon_zero, map_zero]
  rfl

/-- Nested restrictions of original completed elements intersect at the minimum horizon. -/
theorem completedRestriction_comp (s t : ℝ≥0) (h : IntrinsicSimpleIntegral.Completed N) :
    completedRestriction G N s (completedRestriction G N t h) =
      completedRestriction G N (min s t) h := by
  apply (ElementaryPredictableLp.completed G N).injective
  rw [completed_restriction, completed_restriction, completed_restriction]
  exact PredictableRestriction.horizon_horizon _ μ s t _

/-- The time-t stochastic integral, continuously linear in the full predictable integrand. -/
def atTime (t : ℝ≥0) : ElementaryPredictableLp.Target G N →L[ℝ] Lp ℝ 2 μ :=
  (FullPredictableIntegral.integral G N).toContinuousLinearMap.comp
    (PredictableRestriction.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t)

/-- The stochastic integral on a deterministic time interval `(a,b]`. -/
def onInterval (a b : ℝ≥0) : ElementaryPredictableLp.Target G N →L[ℝ] Lp ℝ 2 μ :=
  (FullPredictableIntegral.integral G N).toContinuousLinearMap.comp
    (PredictableRestriction.interval
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ a b)

/-- The time-indexed integral agrees with restricting the existing completed domain. -/
theorem atTime_completed (t : ℝ≥0) (h : IntrinsicSimpleIntegral.Completed N) :
    atTime G N t (ElementaryPredictableLp.completed G N h) =
      IntrinsicSimpleIntegral.completedIntegral N (completedRestriction G N t h) := by
  rw [← FullPredictableIntegral.integral_completed G N, completed_restriction]
  rfl

/-- Time zero gives the zero random variable. -/
theorem atTime_zero (f : ElementaryPredictableLp.Target G N) : atTime G N 0 f = 0 := by
  change FullPredictableIntegral.integral G N
    (PredictableRestriction.horizon _ μ 0 f) = 0
  rw [PredictableRestriction.horizon_zero]
  exact map_zero _

/-- The finite-horizon integral is contractive in the full integrand norm. -/
theorem norm_atTime_le (t : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    ‖atTime G N t f‖ ≤ ‖f‖ := by
  change ‖FullPredictableIntegral.integral G N _‖ ≤ _
  rw [FullPredictableIntegral.norm_integral]
  exact PredictableRestriction.norm_horizon_le _ μ t f

/-- Ordered time increments equal integration over exactly the intervening interval. -/
theorem atTime_sub_atTime {a b : ℝ≥0} (hab : a ≤ b)
    (f : ElementaryPredictableLp.Target G N) :
    atTime G N b f - atTime G N a f = onInterval G N a b f := by
  change FullPredictableIntegral.integral G N _ -
    FullPredictableIntegral.integral G N _ = _
  calc
    _ = FullPredictableIntegral.integral G N
        (PredictableRestriction.horizon _ μ b f - PredictableRestriction.horizon _ μ a f) :=
      ((FullPredictableIntegral.integral G N).map_sub _ _).symm
    _ = FullPredictableIntegral.integral G N (PredictableRestriction.interval _ μ a b f) :=
      congrArg (FullPredictableIntegral.integral G N)
        (PredictableRestriction.horizon_sub_horizon _ μ hab f)
    _ = _ := rfl

/-- All time-indexed integrals are centered; no additional component identity is inferred. -/
theorem atTime_mean_zero (t : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    (∫ ω, atTime G N t f ω ∂μ) = 0 :=
  FullPredictableIntegral.integral_mean_zero G N _

/-- Earlier integrals and integrals over a subsequent interval are orthogonal,
including different arbitrary predictable integrands. This is an L² identity. -/
theorem inner_atTime_onInterval (a b : ℝ≥0)
    (f g : ElementaryPredictableLp.Target G N) :
    inner ℝ (atTime G N a f) (onInterval G N a b g) = 0 := by
  change inner ℝ (FullPredictableIntegral.integral G N _)
    (FullPredictableIntegral.integral G N _) = 0
  refine (LinearIsometry.inner_map_map (𝕜 := ℝ)
    (E := ElementaryPredictableLp.Target G N) (E' := Lp ℝ 2 μ)
    (FullPredictableIntegral.integral G N) _ _).trans ?_
  change inner ℝ (PredictableRestriction.horizon _ μ a f).val
    (PredictableRestriction.interval _ μ a b g).val = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [PredictableRestriction.horizon_ae_eq
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ a f,
    PredictableRestriction.interval_ae_eq
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ a b g] with p hp hq
  by_cases hpa : p.1 ≤ a
  · simp [hp, hq, not_lt.mpr hpa]
  · simp [hp, hq, hpa]

/-- Exact finite-interval product-energy isometry for arbitrary predictable integrands. -/
theorem onInterval_norm_sq (a b : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    ‖onInterval G N a b f‖ ^ 2 =
      ∫ p in Set.Ioc a b ×ˢ Set.univ, ‖f.val p‖ ^ 2
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  change ‖FullPredictableIntegral.integral G N _‖ ^ 2 = _
  rw [FullPredictableIntegral.norm_integral]
  exact PredictableRestriction.norm_interval_sq _ μ a b f

/-- Exact finite-horizon product-energy isometry, including the zero horizon. -/
theorem atTime_norm_sq (t : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    ‖atTime G N t f‖ ^ 2 =
      ∫ p in Set.Ioc 0 t ×ˢ Set.univ, ‖f.val p‖ ^ 2
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := onInterval_norm_sq G N 0 t f

/-- Interval Itô isometry in time/expectation form, after product integrability. -/
theorem onInterval_norm_sq_time (a b : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    ‖onInterval G N a b f‖ ^ 2 =
      ∫ u in Set.Ioc a b, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  rw [onInterval_norm_sq]
  simpa only [Measure.restrict_univ] using setIntegral_prod
    (s := Set.Ioc a b) (t := Set.univ)
    (fun p : ℝ≥0 × Ω ↦ ‖f.val p‖ ^ 2)
    ((Lp.memLp f.val).integrable_norm_pow (by norm_num : 2 ≠ 0)).integrableOn

/-- Finite-horizon Itô isometry for every full predictable integrand, with the
manuscript's original time measure and spatial covariance Hilbert norm. -/
theorem atTime_norm_sq_time (t : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    ‖atTime G N t f‖ ^ 2 =
      ∫ u in Set.Ioc 0 t, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure :=
  onInterval_norm_sq_time G N 0 t f

/-- The exact quadratic energy of an ordered stochastic-integral increment. -/
theorem increment_norm_sq {a b : ℝ≥0} (hab : a ≤ b)
    (f : ElementaryPredictableLp.Target G N) :
    ‖atTime G N b f - atTime G N a f‖ ^ 2 =
      ∫ u in Set.Ioc a b, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  rw [atTime_sub_atTime G N hab]
  exact onInterval_norm_sq_time G N a b f

/-- The time-indexed stochastic integral is continuous in stochastic L². This
asserts mean-square continuity, without selecting continuous sample paths. -/
theorem continuous_atTime (f : ElementaryPredictableLp.Target G N) :
    Continuous (fun t : ℝ≥0 ↦ atTime G N t f) := by
  have := N.gaussian.isProbabilityMeasure
  exact (FullPredictableIntegral.integral G N).continuous.comp
    (HorizonContinuity.continuous_horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) f)

/-- Increasing finite horizons recover the previously constructed global integral in L². -/
theorem tendsto_atTime_atTop (f : ElementaryPredictableLp.Target G N) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ atTime G N t f) Filter.atTop
      (𝓝 (FullPredictableIntegral.integral G N f)) := by
  have := N.gaussian.isProbabilityMeasure
  exact (FullPredictableIntegral.integral G N).continuous.tendsto f |>.comp
    (HorizonContinuity.tendsto_horizon_atTop
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) f)

/-- Horizon restriction on the original covariance-null completion is strongly continuous. -/
theorem continuous_completedRestriction (h : IntrinsicSimpleIntegral.Completed N) :
    Continuous (fun t : ℝ≥0 ↦ completedRestriction G N t h) := by
  have := N.gaussian.isProbabilityMeasure
  exact (FullPredictableIntegral.equiv G N).symm.continuous.comp
    (HorizonContinuity.continuous_horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (ElementaryPredictableLp.completed G N h))

/-- Increasing horizons recover each original completed integrand in its original norm. -/
theorem tendsto_completedRestriction_atTop (h : IntrinsicSimpleIntegral.Completed N) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ completedRestriction G N t h) Filter.atTop (𝓝 h) := by
  have := N.gaussian.isProbabilityMeasure
  change Filter.Tendsto (fun t : ℝ≥0 ↦ (FullPredictableIntegral.equiv G N).symm
    (PredictableRestriction.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t
      (ElementaryPredictableLp.completed G N h))) Filter.atTop (𝓝 h)
  simpa only [Function.comp_def, FullPredictableIntegral.equiv_symm_completed] using
    (FullPredictableIntegral.equiv G N).symm.continuous.tendsto
      (ElementaryPredictableLp.completed G N h) |>.comp
        (HorizonContinuity.tendsto_horizon_atTop
          (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
          (ElementaryPredictableLp.completed G N h))

/-- Stochastic-integral approximation errors are controlled uniformly over all horizons. -/
theorem dist_atTime_le (t : ℝ≥0) (f g : ElementaryPredictableLp.Target G N) :
    dist (atTime G N t f) (atTime G N t g) ≤ dist f g := by
  simpa only [map_sub, dist_eq_norm] using norm_atTime_le G N t (f - g)

end PAM.HorizonStochasticIntegral
