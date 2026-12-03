module

public import BCCK.AdaptedTimePrimitive
public import BCCK.BackwardTimeAverage

/-! # Actual predictable backward averages of locally square-integrable adapted fields -/

@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.AdaptedPredictableApproximation
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (u : ℝ≥0 → Ω → E)

/-- Original field extended by zero to nonpositive real times. -/
def zeroExtend (r : ℝ) (ω : Ω) : E := (Ioi (0 : ℝ)).indicator (fun r ↦ u r.toNNReal ω) r

omit mΩ [CompleteSpace E] in
/-- Its actual interval primitive is exactly the original nonnegative-time primitive. -/
theorem integral_zeroExtend (r : ℝ) (ω : Ω) :
    (∫ s in (0 : ℝ)..r, zeroExtend u s ω) = AdaptedTimePrimitive.raw u r.toNNReal ω := by
  by_cases hr : 0 ≤ r
  · rw [intervalIntegral.integral_of_le hr]
    change (∫ s in Ioc (0 : ℝ) r, zeroExtend u s ω) =
      ∫ s in Ioc (0 : ℝ) (r.toNNReal : ℝ), u s.toNNReal ω
    rw [Real.coe_toNNReal r hr]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact indicator_of_mem hs.1 _
  · have hr0 : r ≤ 0 := (lt_of_not_ge hr).le
    rw [intervalIntegral.integral_of_ge hr0, Real.toNNReal_of_nonpos hr0]
    have hz : (∫ s in Ioc r (0 : ℝ), zeroExtend u s ω) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact indicator_of_notMem (not_lt.mpr hs.2) _
    rw [hz, neg_zero]
    simp only [AdaptedTimePrimitive.raw, NNReal.coe_zero, Ioc_self, setIntegral_empty]

omit mΩ [NormedSpace ℝ E] [CompleteSpace E] in
/-- The original positive-time good event gives actual local integrability of the zero extension. -/
theorem locallyIntegrable_zeroExtend (ω : Ω) (hω : ω ∈ AdaptedTimePrimitive.good u) :
    LocallyIntegrable (fun r ↦ zeroExtend u r ω) volume := by
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt (|x| + 1)
  have hi : Integrable ((Ioc (0 : ℝ) n).indicator (fun r ↦ u r.toNNReal ω)) volume :=
    (hω n).integrable_indicator measurableSet_Ioc
  refine ⟨Icc (-(n : ℝ)) n, Icc_mem_nhds ?_ ?_, ?_⟩
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]
  · apply hi.integrableOn.congr_fun ?_ measurableSet_Icc
    intro r hr
    by_cases hpos : 0 < r
    · simp only [zeroExtend, indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hpos), indicator_of_mem (show r ∈ Ioc (0 : ℝ) n from ⟨hpos, hr.2⟩)]
    · simp only [zeroExtend, indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hpos),
        indicator_of_notMem (show r ∉ Ioc (0 : ℝ) n from fun h ↦ hpos h.1)]

/-- Actual past time used in the width `1/(n+1)` backward quotient. -/
def pastTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((t : ℝ) - ((n : ℝ) + 1)⁻¹).toNNReal

/-- Backward sampling never uses a future time. -/
theorem pastTime_le (n : ℕ) (t : ℝ≥0) : pastTime n t ≤ t :=
  Real.toNNReal_le_iff_le_coe.mpr (sub_le_self _ (by positivity))

/-- The actual backward sampling time is continuous. -/
theorem continuous_pastTime (n : ℕ) : Continuous (pastTime n) :=
  continuous_real_toNNReal.comp (NNReal.continuous_coe.sub continuous_const)

/-- Actual backward quotient of the constructed original-data continuous primitive. -/
def average (n : ℕ) (t : ℝ≥0) (ω : Ω) : E :=
  ((n : ℝ) + 1) • (AdaptedTimePrimitive.process u t ω - AdaptedTimePrimitive.process u (pastTime n t) ω)

omit mΩ [CompleteSpace E] in
/-- Every actual backward-average path is continuous, including repaired exceptional samples. -/
theorem continuous_average (n : ℕ) (ω : Ω) : Continuous (fun t ↦ average u n t ω) :=
  ((AdaptedTimePrimitive.continuous_process u ω).sub
    ((AdaptedTimePrimitive.continuous_process u ω).comp (continuous_pastTime n))).const_smul _

variable (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsComplete]
  (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsComplete μ]

/-- Actual strong adaptation of the constructed backward average. -/
theorem stronglyAdapted_average [MeasurableSpace E] [BorelSpace E]
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) (ha : StronglyAdapted 𝓕 u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) (n : ℕ) : StronglyAdapted 𝓕 (average u n) := by
  have hp := AdaptedTimePrimitive.stronglyAdapted_process μ 𝓕 u hu ha hloc
  intro t
  exact ((hp t).sub ((hp (pastTime n t)).mono (𝓕.mono (pastTime_le n t)))).const_smul _

/-- Each original-data backward quotient is genuinely strongly predictable. -/
theorem stronglyPredictable_average [MeasurableSpace E] [BorelSpace E]
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) (ha : StronglyAdapted 𝓕 u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) (n : ℕ) : IsStronglyPredictable 𝓕 (average u n) :=
  ContinuousAdaptedPredictable.stronglyPredictable_of_continuous 𝓕 (average u n)
    (stronglyAdapted_average u μ 𝓕 hu ha hloc n) (continuous_average u n)

end BCCK.AdaptedPredictableApproximation
