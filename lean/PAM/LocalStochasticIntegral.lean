module

public import PAM.LocallyPredictableLp
public import PAM.HorizonMartingale

/-!
# Stochastic integration with finite energy on each finite horizon

An integrand is a product-a.e. predictable spatial class with L² energy on
every deterministic finite horizon. Each integral is defined through its
actual finite cutoff in the original completed elementary domain.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.LocalStochasticIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Predictable spatial integrands with finite expected L² energy on each finite horizon. -/
abbrev Target := LocallyPredictableLp.Space
  (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
  (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ

/-- The local stochastic integral at a deterministic time, linear in its integrand. -/
def atTime (t : ℝ≥0) : Target G N →ₗ[ℝ] Lp ℝ 2 μ :=
  (FullPredictableIntegral.integral G N).toLinearMap.comp
    (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t)

/-- The norm is exactly the L² norm of the finite predictable cutoff. -/
theorem norm_atTime (t : ℝ≥0) (f : Target G N) :
    ‖atTime G N t f‖ = ‖LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f‖ :=
  FullPredictableIntegral.norm_integral G N _

/-- Integration depends exactly on the finite-horizon spatial L² class, including
all covariance-null directions. -/
theorem atTime_eq_iff (t : ℝ≥0) (f g : Target G N) :
    atTime G N t f = atTime G N t g ↔
      LocallyPredictableLp.horizon
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f =
      LocallyPredictableLp.horizon
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t g :=
  (FullPredictableIntegral.integral G N).injective.eq_iff

/-- Every larger finite cutoff gives the same integral up to the tested horizon. -/
theorem atTime_eq_of_le {t T : ℝ≥0} (htT : t ≤ T) (f : Target G N) :
    atTime G N t f = HorizonStochasticIntegral.atTime G N t
      (LocallyPredictableLp.horizon
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ T f) := by
  have h := LocallyPredictableLp.horizon_horizon
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t T f
  rw [min_eq_left htT] at h
  exact congrArg (FullPredictableIntegral.integral G N) h.symm

/-- The extension agrees with the old integral on every globally L² integrand. -/
theorem atTime_ofGlobal (t : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    atTime G N t (LocallyPredictableLp.ofGlobal
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ f) =
      HorizonStochasticIntegral.atTime G N t f := by
  exact congrArg (FullPredictableIntegral.integral G N)
    (LocallyPredictableLp.horizon_ofGlobal
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f)

/-- The integral is zero at the initial time. -/
theorem atTime_zero (f : Target G N) : atTime G N 0 f = 0 := by
  rw [atTime_eq_of_le G N (le_refl 0) f, HorizonStochasticIntegral.atTime_zero]

/-- The larger-cutoff construction gives actual past-a.e. strong measurability. -/
theorem aestronglyMeasurable_atTime (t : ℝ≥0) (f : Target G N) :
    AEStronglyMeasurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ t]
      (atTime G N t f) μ := by
  rw [atTime_eq_of_le G N (le_refl t) f]
  exact HorizonAdapted.aestronglyMeasurable_atTime G N t _

/-- Ordered conditional expectations hold for the larger local domain. -/
theorem condExp_atTime {s t : ℝ≥0} (hst : s ≤ t) (f : Target G N) :
    μ[(atTime G N t f : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      atTime G N s f := by
  rw [atTime_eq_of_le G N (le_refl t) f, atTime_eq_of_le G N hst f]
  exact HorizonMartingale.condExp_atTime G N hst _

/-- Conditioning at arbitrary times returns the earlier integral. -/
theorem condExp_atTime_min (s t : ℝ≥0) (f : Target G N) :
    μ[(atTime G N t f : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      atTime G N (min s t) f := by
  rw [atTime_eq_of_le G N (le_max_right s t) f,
    atTime_eq_of_le G N ((min_le_left s t).trans (le_max_left s t)) f]
  exact HorizonMartingale.condExp_atTime_min G N s t _

/-- All completed-past L² tests remain orthogonal to future local integral increments. -/
theorem inner_increment_zero {s t : ℝ≥0} (hst : s ≤ t) (f : Target G N)
    (Z : Lp ℝ 2 μ) (hZ : AEStronglyMeasurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] Z μ) :
    inner ℝ Z (atTime G N t f - atTime G N s f) = 0 := by
  rw [atTime_eq_of_le G N (le_refl t) f, atTime_eq_of_le G N hst f]
  exact HorizonMartingale.inner_increment_zero G N hst _ Z hZ

/-- Conditional expectation of a future local increment is zero. -/
theorem condExp_increment_zero {s t : ℝ≥0} (hst : s ≤ t) (f : Target G N) :
    μ[((atTime G N t f - atTime G N s f) : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ] (fun _ ↦ 0) := by
  rw [atTime_eq_of_le G N (le_refl t) f, atTime_eq_of_le G N hst f]
  exact HorizonMartingale.condExp_increment_zero G N hst _

/-- Every finite-time local integral is centered. -/
theorem atTime_mean_zero (t : ℝ≥0) (f : Target G N) :
    (∫ ω, atTime G N t f ω ∂μ) = 0 :=
  FullPredictableIntegral.integral_mean_zero G N _

/-- Product-form Itô isometry uses the original local field on exactly `(0,t]`. -/
theorem atTime_norm_sq (t : ℝ≥0) (f : Target G N) :
    ‖atTime G N t f‖ ^ 2 =
      ∫ p in Ioc 0 t ×ˢ univ, ‖f.val p‖ ^ 2
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  change ‖FullPredictableIntegral.integral G N
    (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f)‖ ^ 2 = _
  rw [FullPredictableIntegral.ito_isometry]
  rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards [LocallyPredictableLp.horizon_ae_eq
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f] with p hp
  rw [hp]
  by_cases h : p ∈ Ioc 0 t ×ˢ (univ : Set Ω) <;> simp [h]

/-- Local square integrability is supplied before the time/expectation exchange. -/
theorem atTime_norm_sq_time (t : ℝ≥0) (f : Target G N) :
    ‖atTime G N t f‖ ^ 2 =
      ∫ u in Ioc 0 t, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  rw [atTime_norm_sq]
  simpa only [Measure.restrict_univ] using setIntegral_prod
    (s := Ioc 0 t) (t := univ) (fun p : ℝ≥0 × Ω ↦ ‖f.val p‖ ^ 2)
    (LocallyPredictableLp.integrableOn_norm_sq
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t f)

/-- Integration on `(a,b]` uses its actual finite upper cutoff. -/
def onInterval (a b : ℝ≥0) : Target G N →ₗ[ℝ] Lp ℝ 2 μ :=
  (HorizonStochasticIntegral.onInterval G N a b).toLinearMap.comp
    (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ b)

/-- Ordered local integral increments are exactly interval integrals. -/
theorem atTime_sub_atTime {a b : ℝ≥0} (hab : a ≤ b) (f : Target G N) :
    atTime G N b f - atTime G N a f = onInterval G N a b f := by
  rw [atTime_eq_of_le G N (le_refl b) f, atTime_eq_of_le G N hab f]
  exact HorizonStochasticIntegral.atTime_sub_atTime G N hab _

/-- Exact interval energy for the larger local integrand domain. -/
theorem onInterval_norm_sq (a b : ℝ≥0) (f : Target G N) :
    ‖onInterval G N a b f‖ ^ 2 =
      ∫ p in Ioc a b ×ˢ univ, ‖f.val p‖ ^ 2
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  change ‖HorizonStochasticIntegral.onInterval G N a b _‖ ^ 2 = _
  rw [HorizonStochasticIntegral.onInterval_norm_sq]
  apply setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ)
  filter_upwards [LocallyPredictableLp.horizon_ae_eq
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ b f] with p hp hmem
  have h0 : 0 < p.1 := lt_of_le_of_lt bot_le hmem.1.1
  rw [hp, indicator_of_mem (show p ∈ Ioc 0 b ×ˢ (univ : Set Ω) from
    ⟨⟨h0, hmem.1.2⟩, mem_univ _⟩)]

/-- The interval squared spatial norm is genuinely product integrable. -/
theorem integrableOn_interval_norm_sq (a b : ℝ≥0) (f : Target G N) :
    IntegrableOn (fun p : ℝ≥0 × Ω ↦ ‖f.val p‖ ^ 2) (Ioc a b ×ˢ univ)
      (HilbertStepEnergy.timeMeasure.prod μ) := by
  apply (LocallyPredictableLp.integrableOn_norm_sq
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ b f).mono_set
  intro p hp
  exact ⟨⟨lt_of_le_of_lt bot_le hp.1.1, hp.1.2⟩, mem_univ _⟩

/-- Interval Itô isometry in time/expectation form, after actual local integrability. -/
theorem onInterval_norm_sq_time (a b : ℝ≥0) (f : Target G N) :
    ‖onInterval G N a b f‖ ^ 2 =
      ∫ u in Ioc a b, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  rw [onInterval_norm_sq]
  simpa only [Measure.restrict_univ] using setIntegral_prod
    (s := Ioc a b) (t := univ) (fun p : ℝ≥0 × Ω ↦ ‖f.val p‖ ^ 2)
    (integrableOn_interval_norm_sq G N a b f)

/-- Exact quadratic energy of every ordered local integral increment. -/
theorem increment_norm_sq {a b : ℝ≥0} (hab : a ≤ b) (f : Target G N) :
    ‖atTime G N b f - atTime G N a f‖ ^ 2 =
      ∫ u in Ioc a b, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  rw [atTime_sub_atTime G N hab]
  exact onInterval_norm_sq_time G N a b f

/-- Stochastic L² errors are exactly the finite-horizon spatial L² errors. -/
theorem dist_atTime (t : ℝ≥0) (f g : Target G N) :
    dist (atTime G N t f) (atTime G N t g) =
      ‖LocallyPredictableLp.horizon
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t (f - g)‖ := by
  rw [dist_eq_norm, ← map_sub, norm_atTime]

/-- Convergence in the tested finite-horizon energy gives convergence of the
actual stochastic integral in L². No global-energy convergence is required. -/
theorem tendsto_atTime {ι : Type*} {l : Filter ι} (t : ℝ≥0)
    (f : ι → Target G N) (g : Target G N)
    (h : Tendsto (fun i ↦ ‖LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t (f i - g)‖) l (𝓝 0)) :
    Tendsto (fun i ↦ atTime G N t (f i)) l (𝓝 (atTime G N t g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_atTime] using h

/-- Local integrals are continuous in stochastic L² time, using a finite larger
horizon in a neighborhood of each time. -/
theorem continuous_atTime (f : Target G N) :
    Continuous (fun t : ℝ≥0 ↦ atTime G N t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (HorizonStochasticIntegral.continuous_atTime G N
    (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ (t + 1) f)).continuousAt
        |>.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (lt_add_one t)] with u hu
  exact atTime_eq_of_le G N hu.le f

/-- Enlarging a finite cutoff eventually leaves any tested local integral exactly unchanged. -/
theorem eventually_atTime_horizon_eq (t : ℝ≥0) (f : Target G N) :
    ∀ᶠ T : ℝ≥0 in atTop, HorizonStochasticIntegral.atTime G N t
      (LocallyPredictableLp.horizon
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ T f) =
      atTime G N t f := by
  filter_upwards [eventually_ge_atTop t] with T htT
  exact (atTime_eq_of_le G N htT f).symm

end PAM.LocalStochasticIntegral
