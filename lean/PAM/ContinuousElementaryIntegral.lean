module

public import PAM.ContinuousNoise
public import PAM.HorizonMartingale

/-!
# Continuous versions of actual elementary stochastic integrals

Original finite coefficients and sites are retained. The actual coordinate-noise
modifications supply continuous paths, without coefficient boundedness or a
separability assumption on the entire spatial covariance Hilbert space.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

namespace PAM.ContinuousElementaryIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The finite original coefficient sum, using actual continuous coordinate-noise versions. -/
def process (r : IntrinsicSimpleIntegral.Raw N) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ ∑ A ∈ r.support, r A * (A.coefficient ω *
    (ContinuousNoise.version N A.site (min A.right t) ω -
      ContinuousNoise.version N A.site (min A.left t) ω))

/-- Every sample path of the actual finite process is continuous. -/
theorem continuous_path (r : IntrinsicSimpleIntegral.Raw N) (ω : Ω) :
    Continuous (fun t ↦ process N r t ω) := by
  apply continuous_finsetSum
  intro A hA
  exact continuous_const.mul (continuous_const.mul
    (((ContinuousNoise.continuous_version_path N A.site ω).comp
      (continuous_const.min continuous_id)).sub
      ((ContinuousNoise.continuous_version_path N A.site ω).comp
        (continuous_const.min continuous_id))))

/-- Every time section of the finite continuous process is measurable. -/
theorem measurable_section (r : IntrinsicSimpleIntegral.Raw N) (t : ℝ≥0) :
    Measurable (process N r t) := by
  apply Finset.measurable_fun_sum
  intro A hA
  exact (((A.measurable.mono
    ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).le A.left) le_rfl).mul
      ((ContinuousNoise.measurable_version N A.site _).sub
        (ContinuousNoise.measurable_version N A.site _))).const_mul (r A))

/-- The actual finite continuous process is jointly measurable in time and sample. -/
theorem measurable_process (r : IntrinsicSimpleIntegral.Raw N) :
    Measurable (Function.uncurry (process N r)) :=
  measurable_uncurry_of_continuous_of_measurable (continuous_path N r) (measurable_section N r)

variable (G : LocallyFiniteGraph.WeightedGraph V)

/-- The finite continuous process realizes the exact original time-indexed L² integral. -/
theorem process_ae_eq (r : IntrinsicSimpleIntegral.Raw N) (t : ℝ≥0) :
    process N r t =ᵐ[μ]
      HorizonStochasticIntegral.atTime G N t (ElementaryPredictableLp.rawMap G N r) := by
  have hfin : ∀ᵐ ω ∂μ, ∀ A ∈ r.support,
      ContinuousNoise.version N A.site (min A.right t) ω = N.W (min A.right t) A.site ω ∧
      ContinuousNoise.version N A.site (min A.left t) ω = N.W (min A.left t) A.site ω := by
    apply (Filter.eventually_all_finset r.support).mpr
    intro A hA
    exact (ContinuousNoise.version_ae_eq N A.site _).and
      (ContinuousNoise.version_ae_eq N A.site _)
  refine (show process N r t =ᵐ[μ] (fun ω ↦ ∑ A ∈ r.support, r A * (A.coefficient ω *
    (N.W (min A.right t) A.site ω - N.W (min A.left t) A.site ω))) from ?_).trans
    (HorizonAdapted.atTime_rawMap_ae_eq G N t r).symm
  filter_upwards [hfin] with ω hω
  apply Finset.sum_congr rfl
  intro A hA
  rw [(hω A hA).1, (hω A hA).2]

/-- The finite continuous version modifies the previous actual adapted process at each time. -/
theorem process_ae_eq_original (r : IntrinsicSimpleIntegral.Raw N) (t : ℝ≥0) :
    process N r t =ᵐ[μ] HorizonAdapted.process G N (ElementaryPredictableLp.rawMap G N r) t :=
  (process_ae_eq N G r t).trans
    (HorizonAdapted.process_ae_eq G N (ElementaryPredictableLp.rawMap G N r) t).symm

include G in
/-- The original completed natural filtration preserves adaptedness of these versions. -/
theorem stronglyAdapted_process (r : IntrinsicSimpleIntegral.Raw N) :
    StronglyAdapted (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (process N r) := by
  intro t
  apply Measurable.stronglyMeasurable
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq
    (𝓕 := SpatialNoiseFiltration.completedNatural N.W N.measurable μ) (μ := μ)
    (((HorizonAdapted.stronglyAdapted_process G N
      (ElementaryPredictableLp.rawMap G N r)) t).measurable hA)
  filter_upwards [process_ae_eq_original N G r t] with ω hω
  simp only [Set.mem_preimage, hω]

include G in
/-- Every finite continuous-process section is genuinely L². -/
theorem memLp_process (r : IntrinsicSimpleIntegral.Raw N) (t : ℝ≥0) :
    MemLp (process N r t) 2 μ :=
  (memLp_congr_ae (process_ae_eq N G r t)).mpr (Lp.memLp _)

include G in
/-- The actual continuous elementary process is a martingale on the original filtration. -/
theorem martingale_process (r : IntrinsicSimpleIntegral.Raw N) :
    Martingale (process N r)
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ :=
  (HorizonMartingale.martingale_process G N (ElementaryPredictableLp.rawMap G N r)).congr
    (stronglyAdapted_process N G r) (fun t ↦ (process_ae_eq_original N G r t).symm)

include G in
/-- Its original global finite integral is the closing integrable random variable. -/
theorem condExp_global (r : IntrinsicSimpleIntegral.Raw N) (t : ℝ≥0) :
    μ[(IntrinsicSimpleIntegral.integralMap N r : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ t] =ᵐ[μ] process N r t := by
  have h := HorizonMartingale.condExp_global G N t (ElementaryPredictableLp.rawMap G N r)
  rw [FullPredictableIntegral.integral_rawMap] at h
  exact h.trans (process_ae_eq N G r t).symm

end PAM.ContinuousElementaryIntegral
