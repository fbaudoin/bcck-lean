module

public import PAM.JointlyMeasurableVersion
public import PAM.PredictableScalarMultiplier
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Predictable representatives of continuous adapted scalar L² families

Only past time samples are used. Their errors have a summable geometric bound,
so the predictable limit agrees with the prescribed L² class at every fixed
time. The construction needs neither a separable ambient L² space nor right
continuity of the filtration. It asserts a modification, not indistinguishability.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.PredictableFieldLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))

private theorem stronglyPredictable_indicator (S : Set ℝ≥0) (r : ℝ≥0) (H : Ω → ℝ)
    (hH : Measurable[𝓕 r] H)
    (hS : ∀ A, MeasurableSet[𝓕 r] A → MeasurableSet[𝓕.predictable] (S ×ˢ A)) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ S.indicator (fun _ ↦ H ω) t) := by
  apply Measurable.stronglyMeasurable
  apply measurable_of_Iio
  intro a
  have hrect := hS (H ⁻¹' Iio a) (hH measurableSet_Iio)
  have hslab := hS univ MeasurableSet.univ
  by_cases ha : 0 < a
  · convert hrect.union hslab.compl using 1
    ext p
    by_cases hp : p.1 ∈ S <;> simp [Function.uncurry, hp, ha]
  · convert hrect using 1
    ext p
    by_cases hp : p.1 ∈ S <;> simp [Function.uncurry, hp, ha]

/-- A chosen scalar representative measurable in the filtration at its own time. -/
def adaptedRep (X : ℝ≥0 → Lp ℝ 2 μ)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (t : ℝ≥0) : Ω → ℝ :=
  (hA t).mk (X t)

/-- Each chosen representative retains the prescribed scalar L² class. -/
theorem adaptedRep_ae_eq (X : ℝ≥0 → Lp ℝ 2 μ)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (t : ℝ≥0) :
    adaptedRep 𝓕 X hA t =ᵐ[μ] X t := (hA t).ae_eq_mk.symm

/-- A predictable candidate: the initial value at zero and a past sample after its time. -/
def pastSample (X : ℝ≥0 → Lp ℝ 2 μ)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (k : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ ({0} : Set ℝ≥0).indicator (fun _ ↦ adaptedRep 𝓕 X hA 0 ω) t +
    (Ioi (TopologicalSpace.denseSeq ℝ≥0 k)).indicator
      (fun _ ↦ adaptedRep 𝓕 X hA (TopologicalSpace.denseSeq ℝ≥0 k) ω) t

/-- Every candidate uses only a coefficient measurable strictly before the tested time. -/
theorem stronglyPredictable_pastSample (X : ℝ≥0 → Lp ℝ 2 μ)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (k : ℕ) :
    IsStronglyPredictable 𝓕 (pastSample 𝓕 X hA k) := by
  apply StronglyMeasurable.add
  · exact stronglyPredictable_indicator 𝓕 {0} 0 _ (hA 0).stronglyMeasurable_mk.measurable
      (fun _ h ↦ measurableSet_predictable_singleton_bot_prod h)
  · exact stronglyPredictable_indicator 𝓕 _ _ _
      (hA (TopologicalSpace.denseSeq ℝ≥0 k)).stronglyMeasurable_mk.measurable
      (fun _ h ↦ measurableSet_predictable_Ioi_prod h)

/-- A positive time has a strictly earlier dense sample arbitrarily close in L². -/
theorem exists_past_sample (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (n : ℕ) (t : ℝ≥0) :
    ∃ k, t = 0 ∨ (TopologicalSpace.denseSeq ℝ≥0 k < t ∧
      dist (X (TopologicalSpace.denseSeq ℝ≥0 k)) (X t) < (1 / 2 : ℝ) ^ n) := by
  by_cases ht : t = 0
  · exact ⟨0, Or.inl ht⟩
  have ht0 : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
  let U := {u : ℝ≥0 | dist (X u) (X t) < (1 / 2 : ℝ) ^ n}
  have hU : IsOpen U := (hX.dist continuous_const).isOpen_preimage _ isOpen_Iio
  have htU : t ∈ U := by simp [U]
  have hcl : t ∈ closure (Iio t) := by
    rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, ht0⟩)]
    exact le_refl t
  have hne : (U ∩ Iio t).Nonempty := mem_closure_iff_nhds.mp hcl U (hU.mem_nhds htU)
  obtain ⟨k, hs⟩ :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open (hU.inter isOpen_Iio) hne
  exact ⟨k, Or.inr ⟨hs.2, hs.1⟩⟩

/-- Deterministic selection of a strictly past sample at a geometric L² error rate. -/
def index (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (n : ℕ) (t : ℝ≥0) : ℕ :=
  Nat.find (exists_past_sample X hX n t)

/-- The selected candidate is initial at zero or strictly past and L²-close. -/
theorem index_spec (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X) (n : ℕ) (t : ℝ≥0) :
    t = 0 ∨ (TopologicalSpace.denseSeq ℝ≥0 (index X hX n t) < t ∧
      dist (X (TopologicalSpace.denseSeq ℝ≥0 (index X hX n t))) (X t) <
        (1 / 2 : ℝ) ^ n) := Nat.find_spec (exists_past_sample X hX n t)

/-- Actual predictable scalar approximations to the family of L² classes. -/
def approx (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ pastSample 𝓕 X hA (index X hX n t) t ω

/-- The past-sample selection preserves the actual predictable σ-algebra. -/
theorem stronglyPredictable_approx (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (n : ℕ) :
    IsStronglyPredictable 𝓕 (approx 𝓕 X hX hA n) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  apply Measurable.stronglyMeasurable
  apply Measurable.find (fun k ↦ (stronglyPredictable_pastSample 𝓕 X hA k).measurable)
    (fun k ↦ ?_) (fun p ↦ exists_past_sample X hX n p.1)
  have hm := (PredictableScalarMultiplier.measurable_time 𝓕)
  change MeasurableSet ((fun p : ℝ≥0 × Ω ↦ p.1) ⁻¹'
    ({0} ∪ (Ioi (TopologicalSpace.denseSeq ℝ≥0 k) ∩
      {t | dist (X (TopologicalSpace.denseSeq ℝ≥0 k)) (X t) < (1 / 2 : ℝ) ^ n})))
  exact ((measurableSet_singleton 0).union
    (isOpen_Ioi.inter ((continuous_const.dist hX).isOpen_preimage _
      isOpen_Iio)).measurableSet).preimage hm

/-- At zero, every approximation equals the chosen initial adapted representative. -/
theorem approx_zero (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (n : ℕ) :
    approx 𝓕 X hX hA n 0 = adaptedRep 𝓕 X hA 0 := by
  funext ω
  simp [approx, pastSample]

/-- At a positive time the approximation equals its strictly past adapted representative. -/
theorem approx_of_pos (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    approx 𝓕 X hX hA n t =
      adaptedRep 𝓕 X hA (TopologicalSpace.denseSeq ℝ≥0 (index X hX n t)) := by
  have hs := (index_spec X hX n t).resolve_left (ne_of_gt ht)
  funext ω
  simp [approx, pastSample, ne_of_gt ht, hs.1]

/-- Every approximation agrees a.e. with an actual scalar L² sample at each time. -/
theorem approx_ae_eq (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (n : ℕ) (t : ℝ≥0) :
    approx 𝓕 X hX hA n t =ᵐ[μ]
      X (if t = 0 then 0 else TopologicalSpace.denseSeq ℝ≥0 (index X hX n t)) := by
  by_cases ht : t = 0
  · subst t
    simpa [approx_zero] using adaptedRep_ae_eq 𝓕 X hA 0
  · rw [ite_eq_right ht,
      approx_of_pos 𝓕 X hX hA n (lt_of_le_of_ne bot_le (Ne.symm ht))]
    exact adaptedRep_ae_eq 𝓕 X hA _

/-- The actual scalar approximation errors have summable geometric L² majorants. -/
theorem eLpNorm_error_le (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (n : ℕ) (t : ℝ≥0) :
    eLpNorm (fun ω ↦ approx 𝓕 X hX hA n t ω - X t ω) 2 μ ≤
      (2 : ℝ≥0∞)⁻¹ ^ n := by
  let s := if t = 0 then 0 else TopologicalSpace.denseSeq ℝ≥0 (index X hX n t)
  have hd : dist (X s) (X t) ≤ (1 / 2 : ℝ) ^ n := by
    by_cases ht : t = 0
    · simp [s, ht]
    · simpa only [s, ite_eq_right ht] using ((index_spec X hX n t).resolve_left ht).2.le
  have heq : (fun ω ↦ approx 𝓕 X hX hA n t ω - X t ω) =ᵐ[μ]
      (fun ω ↦ (X s - X t) ω) :=
    ((approx_ae_eq 𝓕 X hX hA n t).sub (Filter.EventuallyEq.rfl)).trans
      (Lp.coeFn_sub _ _).symm
  rw [eLpNorm_congr_ae heq, ← Lp.enorm_def, ← ofReal_norm, ← dist_eq_norm]
  calc
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hd
    _ = _ := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

variable [IsProbabilityMeasure μ]

/-- At every fixed time the predictable approximations converge a.s. to the prescribed class. -/
theorem ae_tendsto_approx (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ approx 𝓕 X hX hA n t ω) atTop (𝓝 (X t ω)) := by
  have hm n : AEStronglyMeasurable (fun ω ↦ approx 𝓕 X hX hA n t ω - X t ω) μ :=
    ((stronglyPredictable_approx 𝓕 X hX hA n).stronglyAdapted t).mono (𝓕.le t)
      |>.aestronglyMeasurable.sub (Lp.aestronglyMeasurable (X t))
  have hint : (∫⁻ ω, ∑' n, ‖approx 𝓕 X hX hA n t ω - X t ω‖ₑ ∂μ) < ∞ := by
    rw [lintegral_tsum (fun n ↦ (hm n).enorm)]
    apply lt_of_le_of_lt (b := ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) ?_ ?_
    · apply tsum_le_tsum
      intro n
      exact (lintegral_enorm_le_eLpNorm_one.trans
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))).trans
          (eLpNorm_error_le 𝓕 X hX hA n t)
    · simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
        (ENNReal.ofNat_lt_top : (2 : ℝ≥0∞) < ∞)
  have hae := ae_lt_top' (AEMeasurable.tsum (fun n ↦ (hm n).enorm)) hint.ne
  filter_upwards [hae] with ω hω
  have hz := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  simpa only [enorm_neg, neg_sub] using hz

/-- A concrete scalar predictable version of a continuous adapted L² family. -/
def version (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ limUnder atTop (fun n ↦ approx 𝓕 X hX hA n t ω)

omit [IsProbabilityMeasure μ] in
/-- The version is measurable for the original predictable σ-algebra. -/
theorem stronglyPredictable_version (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) :
    IsStronglyPredictable 𝓕 (version 𝓕 X hX hA) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact StronglyMeasurable.limUnder (fun n ↦ stronglyPredictable_approx 𝓕 X hX hA n)

/-- Agreement with the prescribed L² section holds at every deterministic time. -/
theorem version_ae_eq (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (t : ℝ≥0) :
    version 𝓕 X hX hA t =ᵐ[μ] X t := by
  filter_upwards [ae_tendsto_approx 𝓕 X hX hA t] with ω hω
  exact hω.limUnder_eq

/-- Every time section of the predictable version is genuinely square integrable. -/
theorem memLp_version (X : ℝ≥0 → Lp ℝ 2 μ) (hX : Continuous X)
    (hA : ∀ t, AEStronglyMeasurable[𝓕 t] (X t) μ) (t : ℝ≥0) :
    MemLp (version 𝓕 X hX hA t) 2 μ :=
  (memLp_congr_ae (version_ae_eq 𝓕 X hX hA t)).mpr (Lp.memLp (X t))

end PAM.PredictableFieldLimit
