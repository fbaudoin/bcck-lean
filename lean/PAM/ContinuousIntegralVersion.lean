module

public import PAM.ContinuousElementaryIntegral
public import PAM.ContinuousMartingaleLimit
public import PAM.FastIntegralApproximation
public import PAM.JointlyMeasurableVersion

/-!
# Jointly measurable continuous versions of the stochastic-integral martingale

Actual fast elementary approximations converge uniformly in time on one
full-measure event. The exceptional samples are repaired by an entire zero path.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.ContinuousIntegralVersion

/-- One fixed countable dense sequence of nonnegative times. -/
def denseTimes : ℕ → ℝ≥0 := Classical.choose
  (TopologicalSpace.exists_dense_seq (α := ℝ≥0))

/-- The selected sampling sequence is actually dense. -/
theorem denseRange_denseTimes : DenseRange denseTimes :=
  Classical.choose_spec (TopologicalSpace.exists_dense_seq (α := ℝ≥0))

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Continuous elementary approximations selected from actual predictable density. -/
def approximant (f : ElementaryPredictableLp.Target G N) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  ContinuousElementaryIntegral.process N (FastIntegralApproximation.raw G N f n)

/-- Actual terminal differences of the fast elementary sequence. -/
def terminalDifference (f : ElementaryPredictableLp.Target G N) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ IntrinsicSimpleIntegral.integralMap N (FastIntegralApproximation.raw G N f (n + 1)) ω -
    IntrinsicSimpleIntegral.integralMap N (FastIntegralApproximation.raw G N f n) ω

/-- Successive continuous approximants form actual martingale differences. -/
theorem martingale_difference (f : ElementaryPredictableLp.Target G N) (n : ℕ) :
    Martingale (fun t ω ↦ approximant G N f (n + 1) t ω - approximant G N f n t ω)
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ :=
  (ContinuousElementaryIntegral.martingale_process N G _).sub
    (ContinuousElementaryIntegral.martingale_process N G _)

/-- These differences are closed by their actual original elementary terminal integrals. -/
theorem closed_difference (f : ElementaryPredictableLp.Target G N) (n : ℕ) (t : ℝ≥0) :
    (fun ω ↦ approximant G N f (n + 1) t ω - approximant G N f n t ω) =ᵐ[μ]
      μ[terminalDifference G N f n |
        SpatialNoiseFiltration.completedNatural N.W N.measurable μ t] := by
  have := N.gaussian.isProbabilityMeasure
  exact ((condExp_sub
    ((Lp.memLp _).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞)))
    ((Lp.memLp _).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))) _).trans
      ((ContinuousElementaryIntegral.condExp_global N G _ t).sub
        (ContinuousElementaryIntegral.condExp_global N G _ t))).symm

/-- The concrete fast terminal differences satisfy the maximal-limit error bound. -/
theorem norm_terminalDifference (f : ElementaryPredictableLp.Target G N) (n : ℕ) :
    ENNReal.ofReal (∫ ω, |terminalDifference G N f n ω| ∂μ) ≤
      ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 := by
  simpa only [terminalDifference, one_div] using
    FastIntegralApproximation.norm_terminalDiff G N f n

/-- The actual continuous martingale version, jointly measurable and zero-repaired
outside the common convergence event. -/
def process (f : ElementaryPredictableLp.Target G N) : ℝ≥0 → Ω → ℝ :=
  ContinuousMartingaleLimit.version (approximant G N f) denseTimes

/-- Every selected sample path is continuous, including exceptional samples. -/
theorem continuous_path (f : ElementaryPredictableLp.Target G N) (ω : Ω) :
    Continuous (fun t ↦ process G N f t ω) :=
  ContinuousMartingaleLimit.continuous_version (approximant G N f) denseTimes denseRange_denseTimes
    (fun n ω ↦ ContinuousElementaryIntegral.continuous_path N
      (FastIntegralApproximation.raw G N f n) ω) ω

/-- The actual continuous version is jointly measurable for time/sample product measurability. -/
theorem measurable_process (f : ElementaryPredictableLp.Target G N) :
    Measurable (Function.uncurry (process G N f)) :=
  ContinuousMartingaleLimit.measurable_version (approximant G N f) denseTimes
    (fun n ↦ ContinuousElementaryIntegral.measurable_process N
      (FastIntegralApproximation.raw G N f n))

/-- Fast elementary approximations converge uniformly over all times on one common
full-measure sample event, rather than on separately chosen fixed-time events. -/
theorem ae_tendstoUniformly (f : ElementaryPredictableLp.Target G N) :
    ∀ᵐ ω ∂μ, TendstoUniformly (fun n t ↦ approximant G N f n t ω)
      (fun t ↦ process G N f t ω) atTop := by
  have := N.gaussian.isProbabilityMeasure
  exact ContinuousMartingaleLimit.ae_tendstoUniformly_version
    (𝓕 := SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
    (approximant G N f) (terminalDifference G N f)
    (fun n ω ↦ ContinuousElementaryIntegral.continuous_path N
      (FastIntegralApproximation.raw G N f n) ω)
    (martingale_difference G N f) (FastIntegralApproximation.integrable_terminalDiff G N f)
    (closed_difference G N f) (norm_terminalDifference G N f)
    denseTimes denseRange_denseTimes

/-- At each deterministic time the continuous version represents the original stochastic
L² class. -/
theorem process_ae_eq (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    process G N f t =ᵐ[μ] HorizonStochasticIntegral.atTime G N t f := by
  have := N.gaussian.isProbabilityMeasure
  apply ContinuousMartingaleLimit.version_ae_eq_of_tendstoInMeasure
    (𝓕 := SpatialNoiseFiltration.completedNatural N.W N.measurable μ) (approximant G N f)
    (terminalDifference G N f)
    (fun n ω ↦ ContinuousElementaryIntegral.continuous_path N
      (FastIntegralApproximation.raw G N f n) ω)
    (fun n ↦ ContinuousElementaryIntegral.measurable_process N
      (FastIntegralApproximation.raw G N f n))
    (martingale_difference G N f) (FastIntegralApproximation.integrable_terminalDiff G N f)
    (closed_difference G N f) (norm_terminalDifference G N f)
    denseTimes denseRange_denseTimes t _
  exact TendstoInMeasure.congr_left
    (fun n ↦ (ContinuousElementaryIntegral.process_ae_eq N G _ t).symm)
    (tendstoInMeasure_of_tendsto_Lp (FastIntegralApproximation.tendsto_atTime G N f t))

/-- This is a modification of the original adapted process, with fixed-time a.e. equality. -/
theorem process_ae_eq_original (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    process G N f t =ᵐ[μ] HorizonAdapted.process G N f t :=
  (process_ae_eq G N f t).trans (HorizonAdapted.process_ae_eq G N f t).symm

/-- The continuous version also modifies the independently constructed jointly
measurable version. -/
theorem process_ae_eq_joint (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    process G N f t =ᵐ[μ] JointlyMeasurableIntegral.process G N f t :=
  (process_ae_eq G N f t).trans (JointlyMeasurableIntegral.process_ae_eq G N f t).symm

/-- The original completed filtration preserves adaptedness under the fixed-time a.e. changes. -/
theorem stronglyAdapted_process (f : ElementaryPredictableLp.Target G N) :
    StronglyAdapted (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (process G N f) := by
  intro t
  apply Measurable.stronglyMeasurable
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq
    (𝓕 := SpatialNoiseFiltration.completedNatural N.W N.measurable μ) (μ := μ)
    (((HorizonAdapted.stronglyAdapted_process G N f) t).measurable hA)
  filter_upwards [process_ae_eq_original G N f t] with ω hω
  simp only [Set.mem_preimage, hω]

/-- Continuous adapted paths give an actual strongly progressive process. -/
theorem isStronglyProgressive_process (f : ElementaryPredictableLp.Target G N) :
    IsStronglyProgressive (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (process G N f) :=
  (stronglyAdapted_process G N f).isStronglyProgressive_of_continuous (continuous_path G N f)

/-- The continuous modification is a martingale on exactly the original completed filtration. -/
theorem martingale_process (f : ElementaryPredictableLp.Target G N) :
    Martingale (process G N f)
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ :=
  (HorizonMartingale.martingale_process G N f).congr (stronglyAdapted_process G N f)
    (fun t ↦ (process_ae_eq_original G N f t).symm)

/-- Every time section is genuinely square integrable. -/
theorem memLp_process (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    MemLp (process G N f t) 2 μ :=
  (memLp_congr_ae (process_ae_eq G N f t)).mpr (Lp.memLp _)

/-- The original global integral closes the continuous version by actual conditional
expectations. -/
theorem condExp_global (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    μ[(FullPredictableIntegral.integral G N f : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ t] =ᵐ[μ] process G N f t :=
  (HorizonMartingale.condExp_global G N t f).trans (process_ae_eq G N f t).symm

/-- The continuous version retains the exact finite-horizon scalar Itô identity. -/
theorem process_ito_isometry (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    (∫ ω, (process G N f t ω) ^ 2 ∂μ) =
      ∫ u in Set.Ioc 0 t, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure :=
  (integral_congr_ae ((process_ae_eq_original G N f t).fun_comp (fun x : ℝ ↦ x ^ 2))).trans
    (HorizonAdapted.process_ito_isometry G N f t)

/-- Continuous modifications are unique up to one common full-measure event.
This does not assert indistinguishability from arbitrary noncontinuous representatives. -/
theorem indistinguishable_of_continuous (f : ElementaryPredictableLp.Target G N)
    (Y : ℝ≥0 → Ω → ℝ) (hY : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hmod : ∀ t, Y t =ᵐ[μ] HorizonStochasticIntegral.atTime G N t f) :
    ∀ᵐ ω ∂μ, ∀ t, process G N f t ω = Y t ω :=
  JointlyMeasurableVersion.ae_all_eq_of_continuous _ _ (continuous_path G N f) hY
    (fun t ↦ (process_ae_eq G N f t).trans (hmod t).symm)

end PAM.ContinuousIntegralVersion
