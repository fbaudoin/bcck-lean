module

public import PAM.LocalStochasticIntegral
public import PAM.ContinuousHorizonPatch
public import PAM.ContinuousIntegralVersion

/-!
# Continuous martingales for predictable integrands of locally finite L² energy

The actual continuous versions of integer cutoffs are compatible on their
entire overlaps on one full-measure event. Their continuous patch represents
the local stochastic integral, without a globally square-integrable terminal
variable or right-continuous enlargement of the filtration.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.LocalIntegralVersion

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Actual continuous integral versions of the integer-horizon cutoffs. -/
def cutoffProcess (f : LocalStochasticIntegral.Target G N) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  ContinuousIntegralVersion.process G N (LocallyPredictableLp.horizon
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ (n : ℝ≥0) f)

/-- Every cutoff version represents the local integral throughout its horizon. -/
theorem cutoffProcess_ae_eq (f : LocalStochasticIntegral.Target G N) (n : ℕ) (t : ℝ≥0)
    (ht : t ≤ (n : ℝ≥0)) :
    cutoffProcess G N f n t =ᵐ[μ] LocalStochasticIntegral.atTime G N t f := by
  rw [LocalStochasticIntegral.atTime_eq_of_le G N ht f]
  exact ContinuousIntegralVersion.process_ae_eq G N _ t

/-- The concrete integer cutoff versions satisfy every fixed-time overlap obligation. -/
theorem cutoffProcess_compatible (f : LocalStochasticIntegral.Target G N)
    (n m : ℕ) (t : ℝ≥0) (htn : t ≤ (n : ℝ≥0)) (htm : t ≤ (m : ℝ≥0)) :
    cutoffProcess G N f n t =ᵐ[μ] cutoffProcess G N f m t :=
  (cutoffProcess_ae_eq G N f n t htn).trans (cutoffProcess_ae_eq G N f m t htm).symm

/-- The actual continuous local stochastic-integral version, repaired by one entire
zero path outside the common horizon-compatibility event. -/
def process (f : LocalStochasticIntegral.Target G N) : ℝ≥0 → Ω → ℝ :=
  ContinuousHorizonPatch.process (cutoffProcess G N f)

/-- Every selected local integral path is continuous, including exceptional samples. -/
theorem continuous_path (f : LocalStochasticIntegral.Target G N) (ω : Ω) :
    Continuous (fun t ↦ process G N f t ω) :=
  ContinuousHorizonPatch.continuous_path (cutoffProcess G N f)
    (fun n ↦ ContinuousIntegralVersion.continuous_path G N (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ (n : ℝ≥0) f)) ω

/-- Joint time/sample measurability holds for the actual patched process. -/
theorem measurable_process (f : LocalStochasticIntegral.Target G N) :
    Measurable (Function.uncurry (process G N f)) :=
  ContinuousHorizonPatch.measurable_process (cutoffProcess G N f)
    (fun n ↦ ContinuousIntegralVersion.measurable_process G N (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ (n : ℝ≥0) f))

/-- One full-measure event identifies the local process with every entire integer cutoff. -/
theorem ae_all_eq_on_horizon (f : LocalStochasticIntegral.Target G N) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) →
      process G N f t ω = cutoffProcess G N f n t ω :=
  ContinuousHorizonPatch.ae_all_eq_on_horizon (cutoffProcess G N f)
    (fun n ↦ ContinuousIntegralVersion.continuous_path G N (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ (n : ℝ≥0) f))
    (cutoffProcess_compatible G N f)

/-- At every fixed deterministic time the continuous patch represents the actual local L² class. -/
theorem process_ae_eq (f : LocalStochasticIntegral.Target G N) (t : ℝ≥0) :
    process G N f t =ᵐ[μ] LocalStochasticIntegral.atTime G N t f := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact (ContinuousHorizonPatch.process_ae_eq (cutoffProcess G N f)
    (fun n ↦ ContinuousIntegralVersion.continuous_path G N (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ (n : ℝ≥0) f))
    (cutoffProcess_compatible G N f) n t hn.le).trans
      (cutoffProcess_ae_eq G N f n t hn.le)

/-- For each real finite horizon, one full-measure event identifies the entire local
path segment with the original continuous version of that cutoff. -/
theorem ae_eq_on_horizon (f : LocalStochasticIntegral.Target G N) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → process G N f t ω =
      ContinuousIntegralVersion.process G N (LocallyPredictableLp.horizon
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ T f) t ω := by
  have h := JointlyMeasurableVersion.ae_all_eq_of_continuous
    (fun t ω ↦ process G N f (min t T) ω)
    (fun t ω ↦ ContinuousIntegralVersion.process G N (LocallyPredictableLp.horizon
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ T f) (min t T) ω)
    (fun ω ↦ (continuous_path G N f ω).comp (continuous_id.min continuous_const))
    (fun ω ↦ (ContinuousIntegralVersion.continuous_path G N _ ω).comp
      (continuous_id.min continuous_const)) (fun t ↦ by
        have hcut := ContinuousIntegralVersion.process_ae_eq G N (LocallyPredictableLp.horizon
          (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ T f) (min t T)
        rw [← LocalStochasticIntegral.atTime_eq_of_le G N (min_le_right t T) f] at hcut
        exact (process_ae_eq G N f (min t T)).trans hcut.symm)
  filter_upwards [h] with ω hω
  intro t ht
  simpa only [min_eq_left ht] using hω t

/-- The original completed filtration transfers actual adaptedness through the fixed-time
modification. No pointwise filtration measurability of stored Lp representatives is assumed. -/
theorem stronglyAdapted_process (f : LocalStochasticIntegral.Target G N) :
    StronglyAdapted (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (process G N f) := by
  intro t
  have h := LocalStochasticIntegral.aestronglyMeasurable_atTime G N t f
  apply Measurable.stronglyMeasurable
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq
    (𝓕 := SpatialNoiseFiltration.completedNatural N.W N.measurable μ) (μ := μ)
    (h.stronglyMeasurable_mk.measurable hA)
  filter_upwards [process_ae_eq G N f t, h.ae_eq_mk] with ω hp hm
  simp only [Set.mem_preimage, hp, hm]

/-- The continuous local version is strongly progressive on the original filtration. -/
theorem isStronglyProgressive_process (f : LocalStochasticIntegral.Target G N) :
    IsStronglyProgressive (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (process G N f) :=
  (stronglyAdapted_process G N f).isStronglyProgressive_of_continuous (continuous_path G N f)

/-- Each local time section is square integrable, despite no finite global energy assumption. -/
theorem memLp_process (f : LocalStochasticIntegral.Target G N) (t : ℝ≥0) :
    MemLp (process G N f t) 2 μ :=
  (memLp_congr_ae (process_ae_eq G N f t)).mpr (Lp.memLp _)

/-- Actual local process sections satisfy the ordered conditional-expectation identity. -/
theorem condExp_process {s t : ℝ≥0} (hst : s ≤ t)
    (f : LocalStochasticIntegral.Target G N) :
    μ[process G N f t | SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      process G N f s :=
  (condExp_congr_ae (process_ae_eq G N f t)).trans
    ((LocalStochasticIntegral.condExp_atTime G N hst f).trans (process_ae_eq G N f s).symm)

/-- The continuous local stochastic integral is a square-integrable martingale,
without a global closing variable or uniform-integrability hypothesis. -/
theorem martingale_process (f : LocalStochasticIntegral.Target G N) :
    Martingale (process G N f)
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ :=
  ⟨stronglyAdapted_process G N f, fun _ _ hst ↦ condExp_process G N hst f⟩

/-- Conditional expectation at arbitrary deterministic times gives the earlier local section. -/
theorem condExp_process_min (s t : ℝ≥0) (f : LocalStochasticIntegral.Target G N) :
    μ[process G N f t | SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] =ᵐ[μ]
      process G N f (min s t) :=
  (condExp_congr_ae (process_ae_eq G N f t)).trans
    ((LocalStochasticIntegral.condExp_atTime_min G N s t f).trans
      (process_ae_eq G N f (min s t)).symm)

/-- The initial section is zero almost everywhere with the original null-zero-slice convention. -/
theorem process_zero_ae (f : LocalStochasticIntegral.Target G N) :
    process G N f 0 =ᵐ[μ] (fun _ ↦ 0) := by
  have h := process_ae_eq G N f 0
  rw [LocalStochasticIntegral.atTime_zero] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 μ)

/-- Local time sections remain centered. -/
theorem process_mean_zero (f : LocalStochasticIntegral.Target G N) (t : ℝ≥0) :
    (∫ ω, process G N f t ω ∂μ) = 0 :=
  (integral_congr_ae (process_ae_eq G N f t)).trans
    (LocalStochasticIntegral.atTime_mean_zero G N t f)

/-- The local continuous process retains the exact finite-horizon Itô identity. -/
theorem process_ito_isometry (f : LocalStochasticIntegral.Target G N) (t : ℝ≥0) :
    (∫ ω, (process G N f t ω) ^ 2 ∂μ) =
      ∫ u in Ioc 0 t, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  calc
    _ = ∫ ω, (LocalStochasticIntegral.atTime G N t f ω) ^ 2 ∂μ :=
      integral_congr_ae ((process_ae_eq G N f t).fun_comp (fun x : ℝ ↦ x ^ 2))
    _ = ‖LocalStochasticIntegral.atTime G N t f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
      simp only [pow_two]
    _ = _ := LocalStochasticIntegral.atTime_norm_sq_time G N t f

/-- The continuous process's actual increments have the exact intervening local energy. -/
theorem process_increment_ito_isometry {a b : ℝ≥0} (hab : a ≤ b)
    (f : LocalStochasticIntegral.Target G N) :
    (∫ ω, (process G N f b ω - process G N f a ω) ^ 2 ∂μ) =
      ∫ u in Ioc a b, (∫ ω, ‖f.val (u, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  calc
    _ = ∫ ω, ((LocalStochasticIntegral.atTime G N b f -
        LocalStochasticIntegral.atTime G N a f) : Lp ℝ 2 μ) ω ^ 2 ∂μ :=
      integral_congr_ae (((process_ae_eq G N f b).sub (process_ae_eq G N f a)).trans
        (Lp.coeFn_sub _ _).symm |>.fun_comp (fun x : ℝ ↦ x ^ 2))
    _ = ‖LocalStochasticIntegral.atTime G N b f - LocalStochasticIntegral.atTime G N a f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
      simp only [pow_two]
    _ = _ := LocalStochasticIntegral.increment_norm_sq G N hab f

/-- Continuous local modifications of the same stochastic L² family are indistinguishable. -/
theorem indistinguishable_of_continuous (f : LocalStochasticIntegral.Target G N)
    (Y : ℝ≥0 → Ω → ℝ) (hY : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hmod : ∀ t, Y t =ᵐ[μ] LocalStochasticIntegral.atTime G N t f) :
    ∀ᵐ ω ∂μ, ∀ t, process G N f t ω = Y t ω :=
  JointlyMeasurableVersion.ae_all_eq_of_continuous _ _ (continuous_path G N f) hY
    (fun t ↦ (process_ae_eq G N f t).trans (hmod t).symm)

/-- Additivity of the selected continuous versions holds up to indistinguishability
for each fixed pair of local integrands. -/
theorem process_add (f g : LocalStochasticIntegral.Target G N) :
    ∀ᵐ ω ∂μ, ∀ t, process G N (f + g) t ω = process G N f t ω + process G N g t ω := by
  apply indistinguishable_of_continuous G N (f + g) _
    (fun ω ↦ (continuous_path G N f ω).add (continuous_path G N g ω))
  intro t
  rw [map_add]
  exact ((process_ae_eq G N f t).add (process_ae_eq G N g t)).trans (Lp.coeFn_add _ _).symm

/-- Scalar linearity of the selected continuous versions holds on one full-measure event
for each fixed scalar and integrand. -/
theorem process_smul (c : ℝ) (f : LocalStochasticIntegral.Target G N) :
    ∀ᵐ ω ∂μ, ∀ t, process G N (c • f) t ω = c • process G N f t ω := by
  apply indistinguishable_of_continuous G N (c • f) (fun t ω ↦ c • process G N f t ω)
    (fun ω ↦ (continuous_path G N f ω).const_smul c)
  intro t
  rw [map_smul]
  exact ((process_ae_eq G N f t).const_smul c).trans (Lp.coeFn_smul c _).symm

/-- The new local continuous version extends the old global continuous version up to
indistinguishability on one common event, rather than only at fixed times. -/
theorem process_ofGlobal (f : ElementaryPredictableLp.Target G N) :
    ∀ᵐ ω ∂μ, ∀ t, process G N (LocallyPredictableLp.ofGlobal
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ f) t ω =
      ContinuousIntegralVersion.process G N f t ω := by
  apply indistinguishable_of_continuous G N _ _ (ContinuousIntegralVersion.continuous_path G N f)
  intro t
  rw [LocalStochasticIntegral.atTime_ofGlobal]
  exact ContinuousIntegralVersion.process_ae_eq G N f t

end PAM.LocalIntegralVersion
