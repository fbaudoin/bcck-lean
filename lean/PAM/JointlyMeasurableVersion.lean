module

public import PAM.HorizonMartingale
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Jointly measurable representatives of continuous L² families

A countable dense sequence of time samples is selected at a summable L² error
rate. Their measurable representative limit gives a modification at every fixed
time. No separability of the whole L² space is needed.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.JointlyMeasurableVersion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A countable family of actual stochastic L² time samples. -/
def sample (X : ℝ≥0 → Lp ℝ 2 μ) (k : ℕ) : Lp ℝ 2 μ :=
  X (TopologicalSpace.denseSeq ℝ≥0 k)

/-- Continuity makes countably many sampled classes dense along the actual family. -/
theorem exists_sample (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (n : ℕ) (t : ℝ≥0) :
    ∃ k, dist (sample X k) (X t) < (1 / 2 : ℝ) ^ n := by
  have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have hn : {u : ℝ≥0 | dist (X u) (X t) < (1 / 2 : ℝ) ^ n} ∈ 𝓝 t :=
    (hX.tendsto t).eventually (Metric.ball_mem_nhds _ hpos)
  obtain ⟨u, ⟨k, rfl⟩, hu⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_nhds_nonempty hn
  exact ⟨k, hu⟩

/-- Measurable selection of a time sample at a summable error rate. -/
def index (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (n : ℕ) (t : ℝ≥0) : ℕ :=
  Nat.find (exists_sample X hX n t)

/-- The selected sample really satisfies the prescribed L² error. -/
theorem index_spec (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (n : ℕ) (t : ℝ≥0) :
    dist (sample X (index X hX n t)) (X t) < (1 / 2 : ℝ) ^ n :=
  Nat.find_spec (exists_sample X hX n t)

/-- Actual sample representatives, with the index chosen measurably in time. -/
def approx (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (n : ℕ) : ℝ≥0 × Ω → ℝ :=
  fun p ↦ sample X (index X hX n p.1) p.2

/-- Each approximant is jointly measurable, despite possibly nonseparable ambient L². -/
theorem measurable_approx (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (n : ℕ) :
    Measurable (approx X hX n) := by
  apply Measurable.find
    (fun k ↦ (Lp.stronglyMeasurable (sample X k)).measurable.comp measurable_snd)
    (fun k ↦ ?_) (fun p ↦ exists_sample X hX n p.1)
  exact ((continuous_const.dist hX).isOpen_preimage _ isOpen_Iio).measurableSet.preimage
    measurable_fst

/-- The actual fixed-time errors are bounded in L² by the summable geometric rate. -/
theorem eLpNorm_error_le (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (n : ℕ) (t : ℝ≥0) :
    eLpNorm (fun ω ↦ approx X hX n (t, ω) - X t ω) 2 μ ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  let Y := sample X (index X hX n t)
  have heq : (fun ω ↦ approx X hX n (t, ω) - X t ω) =ᵐ[μ] (fun ω ↦ (Y - X t) ω) :=
    (Lp.coeFn_sub Y (X t)).symm
  rw [eLpNorm_congr_ae heq, ← Lp.enorm_def, ← ofReal_norm, ← dist_eq_norm]
  calc
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
      ENNReal.ofReal_le_ofReal (index_spec X hX n t).le
    _ = _ := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num


variable [IsProbabilityMeasure μ]

/-- Summability of the actual L¹ error integrals at each fixed time. -/
theorem lintegral_error_sum_lt_top (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (t : ℝ≥0) :
    (∫⁻ ω, ∑' n, ‖approx X hX n (t, ω) - X t ω‖ₑ ∂μ) < ∞ := by
  have hm n : AEStronglyMeasurable (fun ω ↦ approx X hX n (t, ω) - X t ω) μ :=
    (Lp.aestronglyMeasurable (sample X (index X hX n t))).sub (Lp.aestronglyMeasurable (X t))
  rw [lintegral_tsum (fun n ↦ (hm n).enorm)]
  apply lt_of_le_of_lt (b := ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) ?_ ?_
  · apply tsum_le_tsum
    intro n
    exact (lintegral_enorm_le_eLpNorm_one.trans
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))).trans
        (eLpNorm_error_le X hX n t)
  · simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      (ENNReal.ofNat_lt_top : (2 : ℝ≥0∞) < ∞)

/-- The chosen representatives converge almost surely at each fixed time to the actual class. -/
theorem ae_tendsto_approx (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ approx X hX n (t, ω)) atTop (𝓝 (X t ω)) := by
  have hm n : Measurable (fun ω ↦ ‖approx X hX n (t, ω) - X t ω‖ₑ) :=
    ((Lp.stronglyMeasurable (sample X (index X hX n t))).sub
      (Lp.stronglyMeasurable (X t))).measurable.enorm
  have hae := ae_lt_top (Measurable.tsum hm)
    (lintegral_error_sum_lt_top X hX t).ne
  filter_upwards [hae] with ω hω
  have hz := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  simpa only [enorm_neg, neg_sub] using hz

/-- A concrete jointly measurable representative of a continuous L²-valued family. -/
def version (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ limUnder atTop (fun n ↦ approx X hX n (t, ω))

omit [IsProbabilityMeasure μ] in
/-- The actual constructed version is jointly measurable. -/
theorem measurable_version (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) :
    Measurable (Function.uncurry (version X hX)) :=
  (StronglyMeasurable.limUnder (fun n ↦ (measurable_approx X hX n).stronglyMeasurable)).measurable

/-- Every fixed time agrees almost surely with the original L² class. -/
theorem version_ae_eq (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (t : ℝ≥0) :
    version X hX t =ᵐ[μ] X t := by
  filter_upwards [ae_tendsto_approx X hX t] with ω hω
  exact hω.limUnder_eq

omit [IsProbabilityMeasure μ] in
/-- Two continuous modifications that agree at each deterministic time agree on
one common full-measure event at every time. This does not apply to arbitrary
noncontinuous per-time representatives. -/
theorem ae_all_eq_of_continuous (X Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ ω, Continuous (fun t ↦ X t ω))
    (hY : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hfixed : ∀ t, X t =ᵐ[μ] Y t) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := by
  have hc : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      X (TopologicalSpace.denseSeq ℝ≥0 n) ω = Y (TopologicalSpace.denseSeq ℝ≥0 n) ω :=
    ae_all_iff.mpr (fun n ↦ hfixed (TopologicalSpace.denseSeq ℝ≥0 n))
  filter_upwards [hc] with ω hω
  intro t
  exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on t
    (isClosed_eq (hX ω) (hY ω)) hω

end PAM.JointlyMeasurableVersion

namespace PAM.JointlyMeasurableIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- An actual jointly measurable modification of the stochastic-integral family. -/
def process (f : ElementaryPredictableLp.Target G N) : ℝ≥0 → Ω → ℝ :=
  JointlyMeasurableVersion.version (fun t ↦ HorizonStochasticIntegral.atTime G N t f)
    (HorizonStochasticIntegral.continuous_atTime G N f)

/-- Joint measurability holds for the actual time/sample product σ-algebra. -/
theorem measurable_process (f : ElementaryPredictableLp.Target G N) :
    Measurable (Function.uncurry (process G N f)) :=
  JointlyMeasurableVersion.measurable_version _ _

/-- Every deterministic time agrees a.e. with the existing stochastic L² class. -/
theorem process_ae_eq (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    process G N f t =ᵐ[μ] HorizonStochasticIntegral.atTime G N t f := by
  have := N.gaussian.isProbabilityMeasure
  exact JointlyMeasurableVersion.version_ae_eq _ _ t

/-- The joint version modifies the existing strongly adapted representative at each time. -/
theorem process_ae_eq_original (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    process G N f t =ᵐ[μ] HorizonAdapted.process G N f t :=
  (process_ae_eq G N f t).trans (HorizonAdapted.process_ae_eq G N f t).symm

/-- Completion of the original filtration preserves adaptedness under these a.e. changes. -/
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

/-- Every time section of the joint version remains genuinely square integrable. -/
theorem memLp_process (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    MemLp (process G N f t) 2 μ :=
  (memLp_congr_ae (process_ae_eq G N f t)).mpr
    (Lp.memLp (HorizonStochasticIntegral.atTime G N t f))

/-- The jointly measurable modification is a martingale on the original completed filtration. -/
theorem martingale_process (f : ElementaryPredictableLp.Target G N) :
    Martingale (process G N f)
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ :=
  (HorizonMartingale.martingale_process G N f).congr (stronglyAdapted_process G N f)
    (fun t ↦ (process_ae_eq_original G N f t).symm)

/-- The joint modification retains ordered conditional expectation identities. -/
theorem condExp_process {s t : ℝ≥0} (hst : s ≤ t)
    (f : ElementaryPredictableLp.Target G N) :
    μ[process G N f t | SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      process G N f s :=
  (martingale_process G N f).condExp_ae_eq hst

/-- The original global integral closes this same jointly measurable martingale. -/
theorem condExp_global (s : ℝ≥0) (f : ElementaryPredictableLp.Target G N) :
    μ[(FullPredictableIntegral.integral G N f : Ω → ℝ) |
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      process G N f s :=
  (HorizonMartingale.condExp_global G N s f).trans (process_ae_eq G N f s).symm

/-- The joint modification satisfies the original finite-time scalar Itô identity. -/
theorem process_ito_isometry (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    (∫ ω, (process G N f t ω) ^ 2 ∂μ) =
      ∫ u in Ioc 0 t, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure :=
  (integral_congr_ae ((process_ae_eq_original G N f t).fun_comp
    (fun x : ℝ ↦ x ^ 2))).trans (HorizonAdapted.process_ito_isometry G N f t)

end PAM.JointlyMeasurableIntegral
