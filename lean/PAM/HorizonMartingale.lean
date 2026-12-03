module

public import PAM.ElementaryMartingale
public import PAM.L2ConditionalZero
public import PAM.HorizonAdapted
public import Mathlib.Probability.Martingale.Basic

/-!
# Conditional expectations and martingales of stochastic integrals

Future increments are tested against the entire past-measurable L² subspace.
Actual finite approximations then identify conditional expectations on the
original completed natural filtration, without right continuity.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.HorizonMartingale

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Every L² variable measurable in the entire completed past is orthogonal to
future stochastic-integral increments. Both finite approximation and convergence
are constructed, with no hypothesis restricting the past test to earlier integrals. -/
theorem inner_increment_zero {s t : ℝ≥0} (hst : s ≤ t)
    (f : ElementaryPredictableLp.Target G N) (Z : Lp ℝ 2 μ)
    (hZ : AEStronglyMeasurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] Z μ) :
    inner ℝ Z (HorizonStochasticIntegral.atTime G N t f -
      HorizonStochasticIntegral.atTime G N s f) = 0 := by
  obtain ⟨r, hr, _⟩ := FullPredictableIntegral.exists_raw_approximation G N f
  have hlim := ((HorizonStochasticIntegral.atTime G N t).continuous.tendsto f |>.comp hr).sub
    ((HorizonStochasticIntegral.atTime G N s).continuous.tendsto f |>.comp hr)
  have hi := tendsto_const_nhds.inner hlim (𝕜 := ℝ) (x := Z)
  have hz : (fun n : ℕ ↦ inner ℝ Z
      (HorizonStochasticIntegral.atTime G N t (ElementaryPredictableLp.rawMap G N (r n)) -
        HorizonStochasticIntegral.atTime G N s (ElementaryPredictableLp.rawMap G N (r n)))) =
      (fun _ ↦ (0 : ℝ)) := by
    funext n
    rw [HorizonAdapted.atTime_rawMap, HorizonAdapted.atTime_rawMap]
    exact ElementaryMartingale.inner_increment_zero N hst (r n) Z hZ
  simp only [Function.comp_def] at hi
  rw [hz] at hi
  exact tendsto_nhds_unique hi tendsto_const_nhds

/-- The actual conditional expectation of every future L² increment is zero. -/
theorem condExp_increment_zero {s t : ℝ≥0} (hst : s ≤ t)
    (f : ElementaryPredictableLp.Target G N) :
    μ[((HorizonStochasticIntegral.atTime G N t f -
      HorizonStochasticIntegral.atTime G N s f) : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ] (fun _ ↦ 0) := by
  have := N.gaussian.isProbabilityMeasure
  have hz := L2ConditionalZero.condExp_eq_zero
    ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).le s)
    (HorizonStochasticIntegral.atTime G N t f - HorizonStochasticIntegral.atTime G N s f)
    (fun Z hZ ↦ inner_increment_zero G N hst f Z hZ)
  exact (condExp_congr_ae (m :=
    SpatialNoiseFiltration.completedNatural N.W N.measurable μ s)
    (Lp.coeFn_sub (HorizonStochasticIntegral.atTime G N t f)
      (HorizonStochasticIntegral.atTime G N s f))).symm.trans hz

/-- Ordered conditional expectation for the existing L²-valued stochastic integral. -/
theorem condExp_atTime {s t : ℝ≥0} (hst : s ≤ t)
    (f : ElementaryPredictableLp.Target G N) :
    μ[(HorizonStochasticIntegral.atTime G N t f : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      HorizonStochasticIntegral.atTime G N s f := by
  have := N.gaussian.isProbabilityMeasure
  exact L2ConditionalZero.condExp_eq_of_inner_sub_zero
    ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).le s) _ _
    (HorizonAdapted.aestronglyMeasurable_atTime G N s f)
    (fun Z hZ ↦ inner_increment_zero G N hst f Z hZ)

/-- For arbitrary times, conditioning the integral gives the earlier of the two times. -/
theorem condExp_atTime_min (s t : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    μ[(HorizonStochasticIntegral.atTime G N t f : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      HorizonStochasticIntegral.atTime G N (min s t) f := by
  have := N.gaussian.isProbabilityMeasure
  rcases le_total s t with hst | hts
  · simpa only [min_eq_left hst] using condExp_atTime G N hst f
  · rw [min_eq_right hts]
    exact condExp_of_aestronglyMeasurable'
      ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).le s)
      ((HorizonAdapted.aestronglyMeasurable_atTime G N t f).mono
        ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).mono hts))
      ((Lp.memLp _).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞)))

/-- The original global integral's tail is orthogonal to every completed-past L² test. -/
theorem inner_global_tail_zero (s : ℝ≥0) (f : ElementaryPredictableLp.Target G N)
    (Z : Lp ℝ 2 μ)
    (hZ : AEStronglyMeasurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] Z μ) :
    inner ℝ Z (FullPredictableIntegral.integral G N f -
      HorizonStochasticIntegral.atTime G N s f) = 0 := by
  have hlim := (HorizonStochasticIntegral.tendsto_atTime_atTop G N f).sub
    (tendsto_const_nhds (x := HorizonStochasticIntegral.atTime G N s f))
  have hi := tendsto_const_nhds.inner hlim (𝕜 := ℝ) (x := Z)
  have hz : ∀ᶠ t : ℝ≥0 in atTop, inner ℝ Z
      (HorizonStochasticIntegral.atTime G N t f -
        HorizonStochasticIntegral.atTime G N s f) = 0 := by
    filter_upwards [eventually_ge_atTop s] with t hst
    exact inner_increment_zero G N hst f Z hZ
  have heq : (fun _ : ℝ≥0 ↦ (0 : ℝ)) =ᶠ[atTop] (fun t ↦ inner ℝ Z
      (HorizonStochasticIntegral.atTime G N t f -
        HorizonStochasticIntegral.atTime G N s f)) := by
    filter_upwards [hz] with t ht
    exact ht.symm
  exact tendsto_nhds_unique hi (tendsto_const_nhds.congr' heq)

/-- The time-s integral is the actual conditional expectation of the global L² integral. -/
theorem condExp_global (s : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    μ[(FullPredictableIntegral.integral G N f : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      HorizonStochasticIntegral.atTime G N s f := by
  have := N.gaussian.isProbabilityMeasure
  exact L2ConditionalZero.condExp_eq_of_inner_sub_zero
    ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).le s) _ _
    (HorizonAdapted.aestronglyMeasurable_atTime G N s f)
    (fun Z hZ ↦ inner_global_tail_zero G N s f Z hZ)

/-- Actual adapted representative sections satisfy ordered conditional expectations. -/
theorem condExp_process {s t : ℝ≥0} (hst : s ≤ t)
    (f : ElementaryPredictableLp.Target G N) :
    μ[HorizonAdapted.process G N f t |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      HorizonAdapted.process G N f s :=
  (condExp_congr_ae (HorizonAdapted.process_ae_eq G N f t)).trans
    ((condExp_atTime G N hst f).trans (HorizonAdapted.process_ae_eq G N f s).symm)

/-- The original global integral closes the actual adapted process as a martingale. -/
theorem condExp_global_process (s : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    μ[(FullPredictableIntegral.integral G N f : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      HorizonAdapted.process G N f s :=
  (condExp_global G N s f).trans (HorizonAdapted.process_ae_eq G N f s).symm

/-- Every actual process section is integrable, derived from its arbitrary L² input. -/
theorem integrable_process (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    Integrable (HorizonAdapted.process G N f t) μ := by
  have := N.gaussian.isProbabilityMeasure
  exact (HorizonAdapted.memLp_process G N f t).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))

/-- The constructed time-indexed stochastic integral is a square-integrable martingale
on the original completed natural filtration, without a right-continuous enlargement. -/
theorem martingale_process (f : ElementaryPredictableLp.Target G N) :
    Martingale (HorizonAdapted.process G N f)
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ :=
  ⟨HorizonAdapted.stronglyAdapted_process G N f, fun _ _ hst ↦ condExp_process G N hst f⟩

/-- Actual adapted-process increments have zero conditional expectation in the past. -/
theorem condExp_process_increment_zero {s t : ℝ≥0} (hst : s ≤ t)
    (f : ElementaryPredictableLp.Target G N) :
    μ[(fun ω ↦ HorizonAdapted.process G N f t ω - HorizonAdapted.process G N f s ω) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ] (fun _ ↦ 0) :=
  (condExp_congr_ae ((HorizonAdapted.process_ae_eq G N f t).sub
    (HorizonAdapted.process_ae_eq G N f s))).trans (condExp_increment_zero G N hst f)

/-- Expected integrals over any completed-past measurable event are preserved in time. -/
theorem setIntegral_process_eq {s t : ℝ≥0} (hst : s ≤ t)
    (f : ElementaryPredictableLp.Target G N) {A : Set Ω}
    (hA : MeasurableSet[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] A) :
    (∫ ω in A, HorizonAdapted.process G N f s ω ∂μ) =
      ∫ ω in A, HorizonAdapted.process G N f t ω ∂μ := by
  have := N.gaussian.isProbabilityMeasure
  exact (martingale_process G N f).setIntegral_eq hst hA

end PAM.HorizonMartingale
