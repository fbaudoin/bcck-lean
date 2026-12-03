module

public import PAM.HorizonStochasticIntegral
public import PAM.ElementaryHorizon

/-!
# Elementary agreement and adapted representatives of horizon integrals

The L²-valued family is identified with actual clipped elementary increment
sums and admits a strongly adapted representative, with equality almost
everywhere separately at each time. No common exceptional set or path regularity
is asserted.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

namespace PAM.HorizonAdapted

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Finite clipping realizes the actual predictable horizon restriction. -/
theorem horizon_rawMap (t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N) :
    PredictableRestriction.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t
      (ElementaryPredictableLp.rawMap G N r) =
      ElementaryPredictableLp.rawMap G N (ElementaryHorizon.clipRaw N t r) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [PredictableRestriction.horizon_ae_eq
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t
    (ElementaryPredictableLp.rawMap G N r),
    ElementaryPredictableLp.rawLp_ae_eq G N r,
    ElementaryPredictableLp.rawLp_ae_eq G N (ElementaryHorizon.clipRaw N t r)]
    with p hp hr hc
  rw [hp]
  change (Ioc 0 t ×ˢ univ).indicator (ElementaryPredictableLp.rawLp G N r) p =
    ElementaryPredictableLp.rawLp G N (ElementaryHorizon.clipRaw N t r) p
  rw [hc, ElementaryHorizon.fieldMap_clip]
  by_cases ht : p.1 ∈ Ioc 0 t <;> simp [ht, hr]

/-- Horizon restriction on the original covariance-null completion agrees
with the actual clipped elementary presentation, preserving null-class compatibility. -/
theorem completedRestriction_nullClass (t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N) :
    HorizonStochasticIntegral.completedRestriction G N t
      (IntrinsicSimpleIntegral.nullClass N r : IntrinsicSimpleIntegral.Completed N) =
      (IntrinsicSimpleIntegral.nullClass N (ElementaryHorizon.clipRaw N t r) :
        IntrinsicSimpleIntegral.Completed N) := by
  apply (ElementaryPredictableLp.completed G N).injective
  rw [HorizonStochasticIntegral.completed_restriction,
    ElementaryPredictableLp.completed_nullClass, ElementaryPredictableLp.completed_nullClass]
  exact horizon_rawMap G N t r

/-- The time-indexed integral retains the original clipped finite stochastic sum. -/
theorem atTime_rawMap (t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N) :
    HorizonStochasticIntegral.atTime G N t (ElementaryPredictableLp.rawMap G N r) =
      IntrinsicSimpleIntegral.integralMap N (ElementaryHorizon.clipRaw N t r) := by
  change FullPredictableIntegral.integral G N
    (PredictableRestriction.horizon _ μ t _) = _
  rw [horizon_rawMap, FullPredictableIntegral.integral_rawMap]

/-- The finite-horizon integral has the actual endpoint-minimum increment formula
almost everywhere, retaining every original mass-absorbed coefficient. -/
theorem atTime_rawMap_ae_eq (t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N) :
    HorizonStochasticIntegral.atTime G N t (ElementaryPredictableLp.rawMap G N r) =ᵐ[μ]
      (fun ω ↦ ∑ A ∈ r.support, r A * (A.coefficient ω *
        (N.W (min A.right t) A.site ω - N.W (min A.left t) A.site ω))) := by
  rw [atTime_rawMap]
  exact (IntrinsicSimpleIntegral.integralMap_ae_eq N _).trans
    (Filter.Eventually.of_forall (ElementaryHorizon.rawIntegralMap_clip_apply N t r))

/-- Every time-indexed L² integral admits a strongly measurable representative
in the completed natural filtration at that time. This follows from actual
finite clipped sums and closedness, not from a chosen stored Lp representative. -/
theorem aestronglyMeasurable_atTime (t : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    AEStronglyMeasurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ t]
      (HorizonStochasticIntegral.atTime G N t f) μ := by
  obtain ⟨r, hr, _⟩ := FullPredictableIntegral.exists_raw_approximation G N f
  have hlim := (HorizonStochasticIntegral.atTime G N t).continuous.tendsto f |>.comp hr
  apply (isClosed_aestronglyMeasurable
    ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).le t)).mem_of_tendsto hlim
  exact Filter.Eventually.of_forall (fun n ↦ by
    change AEStronglyMeasurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ t]
      (HorizonStochasticIntegral.atTime G N t (ElementaryPredictableLp.rawMap G N (r n))) μ
    rw [atTime_rawMap]
    exact ElementaryHorizon.aestronglyMeasurable_integralMap_clip N t (r n))

/-- Choose a strongly adapted representative of the horizon integral. The choices
are made separately at each time and assert no path or joint-measurability property. -/
def process (f : ElementaryPredictableLp.Target G N) : ℝ≥0 → Ω → ℝ :=
  fun t ↦ (aestronglyMeasurable_atTime G N t f).mk
    (HorizonStochasticIntegral.atTime G N t f)

/-- The chosen process is strongly adapted to the original completed natural filtration. -/
theorem stronglyAdapted_process (f : ElementaryPredictableLp.Target G N) :
    StronglyAdapted (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (process G N f) :=
  fun t ↦ (aestronglyMeasurable_atTime G N t f).stronglyMeasurable_mk

/-- At each fixed time the adapted representative agrees a.e. with the L² class. -/
theorem process_ae_eq (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    process G N f t =ᵐ[μ] HorizonStochasticIntegral.atTime G N t f :=
  (aestronglyMeasurable_atTime G N t f).ae_eq_mk.symm

/-- Every time section of the chosen adapted process is genuinely square integrable. -/
theorem memLp_process (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    MemLp (process G N f t) 2 μ :=
  (memLp_congr_ae (process_ae_eq G N f t)).mpr
    (Lp.memLp (HorizonStochasticIntegral.atTime G N t f))

/-- The adapted process starts at zero almost everywhere, with the time-zero
endpoint convention inherited from the actual restriction operator. -/
theorem process_zero_ae (f : ElementaryPredictableLp.Target G N) :
    process G N f 0 =ᵐ[μ] (fun _ ↦ 0) := by
  have h := process_ae_eq G N f 0
  rw [HorizonStochasticIntegral.atTime_zero] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 μ)

/-- Every time section of the adapted representative remains centered. -/
theorem process_mean_zero (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    (∫ ω, process G N f t ω ∂μ) = 0 :=
  (integral_congr_ae (process_ae_eq G N f t)).trans
    (HorizonStochasticIntegral.atTime_mean_zero G N t f)

/-- The scalar second moment of the actual adapted process equals the L² norm
of its time-indexed stochastic integral class. -/
theorem process_sq_integral (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    (∫ ω, (process G N f t ω) ^ 2 ∂μ) =
      ‖HorizonStochasticIntegral.atTime G N t f‖ ^ 2 := by
  calc
    _ = ∫ ω, (HorizonStochasticIntegral.atTime G N t f ω) ^ 2 ∂μ :=
      integral_congr_ae ((process_ae_eq G N f t).fun_comp (fun x : ℝ ↦ x ^ 2))
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
      simp only [pow_two]

/-- The actual adapted time section satisfies the manuscript's finite-horizon
Itô second-moment identity, with the original spatial covariance norm. -/
theorem process_ito_isometry (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    (∫ ω, (process G N f t ω) ^ 2 ∂μ) =
      ∫ u in Ioc 0 t, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure :=
  (process_sq_integral G N f t).trans
    (HorizonStochasticIntegral.atTime_norm_sq_time G N t f)

/-- Ordered increments of the actual adapted process have exactly their
intervening spatial time energy. Equalities of representatives are used only a.e. -/
theorem process_increment_isometry (f : ElementaryPredictableLp.Target G N)
    {a b : ℝ≥0} (hab : a ≤ b) :
    (∫ ω, (process G N f b ω - process G N f a ω) ^ 2 ∂μ) =
      ∫ u in Ioc a b, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  calc
    _ = ∫ ω, ((HorizonStochasticIntegral.atTime G N b f -
          HorizonStochasticIntegral.atTime G N a f) ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [process_ae_eq G N f a, process_ae_eq G N f b,
        Lp.coeFn_sub (HorizonStochasticIntegral.atTime G N b f)
          (HorizonStochasticIntegral.atTime G N a f)] with ω ha hb hsub
      rw [ha, hb, hsub]
      rfl
    _ = ‖HorizonStochasticIntegral.atTime G N b f -
          HorizonStochasticIntegral.atTime G N a f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
      simp only [pow_two]
    _ = _ := HorizonStochasticIntegral.increment_norm_sq G N hab f

end PAM.HorizonAdapted
