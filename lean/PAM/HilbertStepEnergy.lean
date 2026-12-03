module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Time energy of finite disjoint spatial steps

The coefficient values may lie in any normed additive group. The only
random integrability assumption is integrability of their squared norms.
The time measure is the restriction of real Lebesgue measure to nonnegative
times, expressed by pullback along the canonical closed embedding.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace PAM.HilbertStepEnergy

variable {Ω E κ : Type*} [NormedAddCommGroup E]

/-- Lebesgue measure on nonnegative real time. -/
noncomputable def timeMeasure : Measure ℝ≥0 :=
  Measure.comap NNReal.toReal volume

/-- The nonnegative-time interval has its original real length. -/
theorem timeMeasure_Ioc (a b : ℝ≥0) :
    timeMeasure (Ioc a b) = ENNReal.ofReal ((b : ℝ) - a) := by
  rw [timeMeasure, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
    NNReal.image_coe_Ioc, Real.volume_Ioc]

/-- Real measure of a nonnegative-time interval, including zero length. -/
theorem timeMeasure_real_Ioc (a b : ℝ≥0) (hab : a ≤ b) :
    timeMeasure.real (Ioc a b) = (b : ℝ) - a := by
  rw [Measure.real, timeMeasure_Ioc, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)

/-- A finite family of spatial coefficients, active on the given time rows. -/
noncomputable def field (I : Finset κ) (a b : κ → ℝ≥0) (X : κ → Ω → E) :
    ℝ≥0 → Ω → E :=
  fun t ω ↦ ∑ i ∈ I, (Ioc (a i) (b i)).indicator (fun _ ↦ X i ω) t

variable [LinearOrder κ]

/-- Chronological separation makes distinct active rows impossible. -/
theorem active_eq (I : Finset κ) (a b : κ → ℝ≥0)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    {t : ℝ≥0} {i j : κ} (hi : i ∈ I) (hj : j ∈ I)
    (hti : t ∈ Ioc (a i) (b i)) (htj : t ∈ Ioc (a j) (b j)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (not_lt_of_ge (hti.2.trans (hsep i hi j hj hij)) htj.1)
  · exact hij
  · exact False.elim (not_lt_of_ge (htj.2.trans (hsep j hj i hi hij)) hti.1)

/-- The squared spatial norm is a sum of disjoint time indicators. -/
theorem norm_field_sq (I : Finset κ) (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j) (t : ℝ≥0) (ω : Ω) :
    ‖field I a b X t ω‖ ^ 2 =
      ∑ i ∈ I, (Ioc (a i) (b i)).indicator (fun _ ↦ ‖X i ω‖ ^ 2) t := by
  classical
  by_cases h : ∃ i ∈ I, t ∈ Ioc (a i) (b i)
  · obtain ⟨i, hi, hti⟩ := h
    have hz (j : κ) (hj : j ∈ I) (hji : j ≠ i) : t ∉ Ioc (a j) (b j) :=
      fun htj ↦ hji (active_eq I a b hsep hj hi htj hti)
    rw [field, Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp only [indicator_of_mem hti]
    · exact fun j hj hji ↦ indicator_of_notMem (hz j hj hji) _
    · exact fun hni ↦ False.elim (hni hi)
    · exact fun j hj hji ↦ indicator_of_notMem (hz j hj hji) _
    · exact fun hni ↦ False.elim (hni hi)
  · have hz (i : κ) (hi : i ∈ I) : t ∉ Ioc (a i) (b i) :=
      fun hti ↦ h ⟨i, hi, hti⟩
    have hleft : field I a b X t ω = 0 :=
      Finset.sum_eq_zero (fun i hi ↦ indicator_of_notMem (hz i hi) _)
    rw [hleft, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact (Finset.sum_eq_zero (fun i hi ↦ indicator_of_notMem (hz i hi) _)).symm

variable [MeasurableSpace Ω]

/-- Each time section has integrable squared spatial norm. -/
theorem integrable_norm_field_sq (μ : Measure Ω) (I : Finset κ)
    (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hX : ∀ i ∈ I, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖field I a b X t ω‖ ^ 2) μ := by
  simp_rw [norm_field_sq I a b X hsep]
  apply integrable_finsetSum I
  intro i hi
  by_cases ht : t ∈ Ioc (a i) (b i)
  · simpa only [indicator_of_mem ht] using hX i hi
  · simp only [indicator_of_notMem ht]
    exact integrable_zero _ _ _

/-- Expectation commutes with the finite row sum because every coefficient
squared norm is integrable. -/
theorem integral_norm_field_sq (μ : Measure Ω) (I : Finset κ)
    (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hX : ∀ i ∈ I, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ) (t : ℝ≥0) :
    (∫ ω, ‖field I a b X t ω‖ ^ 2 ∂μ) =
      ∑ i ∈ I, (Ioc (a i) (b i)).indicator
        (fun _ ↦ ∫ ω, ‖X i ω‖ ^ 2 ∂μ) t := by
  simp_rw [norm_field_sq I a b X hsep]
  rw [integral_finsetSum I]
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases ht : t ∈ Ioc (a i) (b i)
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, integral_zero]
  · intro i hi
    by_cases ht : t ∈ Ioc (a i) (b i)
    · simpa only [indicator_of_mem ht] using hX i hi
    · simp only [indicator_of_notMem ht]
      exact integrable_zero _ _ _

/-- The expected squared spatial norm is genuinely time integrable. -/
theorem integrable_time_integral_norm_field_sq (μ : Measure Ω) (I : Finset κ)
    (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hX : ∀ i ∈ I, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ) :
    Integrable (fun t ↦ ∫ ω, ‖field I a b X t ω‖ ^ 2 ∂μ) timeMeasure := by
  simp_rw [integral_norm_field_sq μ I a b X hsep hX]
  apply integrable_finsetSum I
  intro i hi
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)

/-- The time integral of the expected squared spatial norm is the exact row
energy. All finite expectation exchanges have explicit integrability proofs. -/
theorem time_integral_norm_field_sq (μ : Measure Ω) (I : Finset κ)
    (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hX : ∀ i ∈ I, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ) :
    (∫ t, (∫ ω, ‖field I a b X t ω‖ ^ 2 ∂μ) ∂timeMeasure) =
      ∑ i ∈ I, ((b i : ℝ) - a i) * (∫ ω, ‖X i ω‖ ^ 2 ∂μ) := by
  simp_rw [integral_norm_field_sq μ I a b X hsep hX]
  rw [integral_finsetSum I]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator_const _ measurableSet_Ioc, timeMeasure_real_Ioc _ _ (hab i hi)]
    rfl
  · intro i hi
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)

omit [MeasurableSpace Ω] [LinearOrder κ] in
/-- If every row ends by T, the actual spatial process vanishes outside `(0,T]`. -/
theorem field_eq_zero_outside (I : Finset κ) (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (T : ℝ≥0) (hb : ∀ i ∈ I, b i ≤ T) (t : ℝ≥0) (ht : t ∉ Ioc 0 T) (ω : Ω) :
    field I a b X t ω = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply indicator_of_notMem
  intro hti
  exact ht ⟨lt_of_le_of_lt (show 0 ≤ a i from zero_le) hti.1, hti.2.trans (hb i hi)⟩

/-- The same exact energy formula holds on a finite time horizon containing
all rows. Endpoint zero contributes nothing because the process is zero there. -/
theorem horizon_integral_norm_field_sq (μ : Measure Ω) (I : Finset κ)
    (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hX : ∀ i ∈ I, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ)
    (T : ℝ≥0) (hb : ∀ i ∈ I, b i ≤ T) :
    (∫ t in Ioc 0 T, (∫ ω, ‖field I a b X t ω‖ ^ 2 ∂μ) ∂timeMeasure) =
      ∑ i ∈ I, ((b i : ℝ) - a i) * (∫ ω, ‖X i ω‖ ^ 2 ∂μ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact time_integral_norm_field_sq μ I a b X hab hsep hX
  · intro t ht
    simp only [field_eq_zero_outside I a b X T hb t ht, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), integral_zero]

end PAM.HilbertStepEnergy
