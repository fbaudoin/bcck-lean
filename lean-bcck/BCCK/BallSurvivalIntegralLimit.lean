module

public import BCCK.BallSurvivalPathLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The two actual dominated-convergence passages for original survival

All finite-grid and inner-limit functions are genuinely measurable and bounded.
Only a.e. continuous ORIGINAL paths are needed for the outer limit. Both limits
pass under every finite original measure against every bounded measurable weight;
neither completeness nor a future-path Markov property is supplied.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallSurvivalIntegralLimit
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]

/-- Literal finite-grid continuous survival/core cutoff on the original shifted path. -/
def finiteValue (B : ℝ≥0 → Ω → X) (z : X) (R ρ : ℝ) (h : ℝ≥0) (hh : 0 < h)
    (T : ℝ≥0) (m n : ℕ) (ω : Ω) : ℝ :=
  (BallSurvivalGrid.product (fun u ↦ B (T + u) ω) z R h hh m n).toReal *
    BallSurvivalCutoff.value z ρ m (B (T + h) ω)

/-- Actual inner grid limit with the original open-core endpoint cutoff. -/
def innerValue (B : ℝ≥0 → Ω → X) (z : X) (R ρ : ℝ) (h : ℝ≥0) (hh : 0 < h)
    (T : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  BallSurvivalPathLimit.value (fun u ↦ B (T + u) ω) z R ρ h hh m

/-- The genuine WHOLE-interval strict-survival and original endpoint event, as a scalar bit. -/
def target (B : ℝ≥0 → Ω → X) (z : X) (R ρ : ℝ) (h T : ℝ≥0) (ω : Ω) : ℝ :=
  if (∀ u ≤ h, dist (B (T + u) ω) z < R) ∧ dist (B (T + h) ω) z < ρ then 1 else 0

variable (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (z : X) (R ρ : ℝ) (h : ℝ≥0) (hh : 0 < h) (T : ℝ≥0)

include hB in
/-- The actual extended finite-grid product is measurable before real conversion. -/
theorem measurable_product (m n : ℕ) : Measurable (fun ω ↦
    BallSurvivalGrid.product (fun u ↦ B (T + u) ω) z R h hh m n) := by
  apply Finset.measurable_prod
  intro u _hu
  exact ((BallSurvivalCutoff.continuous z R m).measurable.comp (hB (T + u))).ennreal_ofReal

include hB in
/-- The literal finite real survival/core cutoff is genuinely measurable. -/
theorem measurable_finiteValue (m n : ℕ) : Measurable (finiteValue B z R ρ h hh T m n) :=
  (measurable_product B hB z R h hh T m n).ennreal_toReal.mul
    ((BallSurvivalCutoff.continuous z ρ m).measurable.comp (hB (T + h)))

include hB in
/-- The actual inner infimum is countably measurable, not an assumed path-kernel representative. -/
theorem measurable_innerValue (m : ℕ) : Measurable (innerValue B z R ρ h hh T m) := by
  have hm : Measurable (fun ω ↦ BallSurvivalGrid.inner
      (fun u ↦ B (T + u) ω) z R h hh m) :=
    Measurable.iInf (fun n ↦ measurable_product B hB z R h hh T m n)
  exact hm.ennreal_toReal.mul
    ((BallSurvivalCutoff.continuous z ρ m).measurable.comp (hB (T + h)))

omit [MeasurableSpace X] [BorelSpace X] mΩ in
/-- Finite real cutoffs retain their exact uniform [0,1] bound. -/
theorem finiteValue_mem (m n : ℕ) (ω : Ω) : finiteValue B z R ρ h hh T m n ω ∈ Icc (0 : ℝ) 1 := by
  have hp := BallSurvivalGrid.product_le_one (fun u ↦ B (T + u) ω) z R h hh m n
  have hreal : (BallSurvivalGrid.product (fun u ↦ B (T + u) ω) z R h hh m n).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hp
  exact ⟨mul_nonneg ENNReal.toReal_nonneg (BallSurvivalCutoff.nonneg z ρ m _),
    (mul_le_mul hreal (BallSurvivalCutoff.le_one z ρ m _)
      (BallSurvivalCutoff.nonneg z ρ m _) zero_le_one).trans_eq (one_mul 1)⟩

omit [MeasurableSpace X] [BorelSpace X] mΩ in
/-- The actual inner real cutoffs retain their exact uniform [0,1] bound. -/
theorem innerValue_mem (m : ℕ) (ω : Ω) : innerValue B z R ρ h hh T m ω ∈ Icc (0 : ℝ) 1 := by
  have hp := BallSurvivalGrid.inner_le_one (fun u ↦ B (T + u) ω) z R h hh m
  have hreal : (BallSurvivalGrid.inner (fun u ↦ B (T + u) ω) z R h hh m).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hp
  exact ⟨mul_nonneg ENNReal.toReal_nonneg (BallSurvivalCutoff.nonneg z ρ m _),
    (mul_le_mul hreal (BallSurvivalCutoff.le_one z ρ m _)
      (BallSurvivalCutoff.nonneg z ρ m _) zero_le_one).trans_eq (one_mul 1)⟩

omit [MeasurableSpace X] [BorelSpace X] mΩ in
/-- The first actual pointwise limit needs no continuous-path assumption. -/
theorem tendsto_finiteValue (m : ℕ) (ω : Ω) :
    Tendsto (fun n ↦ finiteValue B z R ρ h hh T m n ω) atTop
      (𝓝 (innerValue B z R ρ h hh T m ω)) :=
  (BallSurvivalGrid.tendsto_real_product (fun u ↦ B (T + u) ω) z R h hh m).mul_const _

variable (Q : Measure Ω) [IsFiniteMeasure Q] (w : Ω → ℝ) (hw : Measurable w)
  (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D)

include hB hw hD hbw in
/-- FIRST genuine DCT: finite ORIGINAL grid products converge under the original finite law. -/
theorem tendsto_inner_integral (m : ℕ) :
    Tendsto (fun n ↦ ∫ ω, w ω * finiteValue B z R ρ h hh T m n ω ∂Q) atTop
      (𝓝 (∫ ω, w ω * innerValue B z R ρ h hh T m ω ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ D)
  · intro n
    exact (hw.mul (measurable_finiteValue B hB z R ρ h hh T m n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro ω
    rw [norm_mul, Real.norm_of_nonneg (finiteValue_mem B z R ρ h hh T m n ω).1]
    exact (mul_le_mul (hbw ω) (finiteValue_mem B z R ρ h hh T m n ω).2
      (finiteValue_mem B z R ρ h hh T m n ω).1 hD).trans_eq (mul_one D)
  · exact Eventually.of_forall (fun ω ↦ tendsto_const_nhds.mul
      (tendsto_finiteValue B z R ρ h hh T m ω))

variable (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))

include hc in
omit [MeasurableSpace X] [BorelSpace X] [IsFiniteMeasure Q] in
/-- A.e. ORIGINAL paths suffice for the true outer pointwise survival/return limit. -/
theorem ae_tendsto_target : ∀ᵐ ω ∂Q,
    Tendsto (fun m ↦ innerValue B z R ρ h hh T m ω) atTop (𝓝 (target B z R ρ h T ω)) := by
  filter_upwards [hc] with ω hω
  exact BallSurvivalPathLimit.tendsto_value (fun u ↦ B (T + u) ω)
    (hω.comp (continuous_const.add continuous_id)) z R ρ h hh

include hB hw hD hbw hc in
/-- SECOND genuine DCT: actual inner limits converge to strict survival AND open-core return. -/
theorem tendsto_target_integral :
    Tendsto (fun m ↦ ∫ ω, w ω * innerValue B z R ρ h hh T m ω ∂Q) atTop
      (𝓝 (∫ ω, w ω * target B z R ρ h T ω ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ D)
  · intro m
    exact (hw.mul (measurable_innerValue B hB z R ρ h hh T m)).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    apply Eventually.of_forall
    intro ω
    rw [norm_mul, Real.norm_of_nonneg (innerValue_mem B z R ρ h hh T m ω).1]
    exact (mul_le_mul (hbw ω) (innerValue_mem B z R ρ h hh T m ω).2
      (innerValue_mem B z R ρ h hh T m ω).1 hD).trans_eq (mul_one D)
  · filter_upwards [ae_tendsto_target B z R ρ h hh T Q hc] with ω hω
    exact tendsto_const_nhds.mul hω

include hB hw hD hbw hc hh in
/-- The literal survival/return product is integrable, without completeness of the raw law. -/
theorem integrable_target : Integrable (fun ω ↦ w ω * target B z R ρ h T ω) Q := by
  have hlim : ∀ᵐ ω ∂Q, Tendsto (fun m ↦ w ω * innerValue B z R ρ h hh T m ω)
      atTop (𝓝 (w ω * target B z R ρ h T ω)) := by
    filter_upwards [ae_tendsto_target B z R ρ h hh T Q hc] with ω hω
    exact tendsto_const_nhds.mul hω
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun m ↦ (hw.mul (measurable_innerValue B hB z R ρ h hh T m)).aestronglyMeasurable) hlim
  apply Integrable.of_bound hm D
  apply Eventually.of_forall
  intro ω
  unfold target
  split_ifs
  · simpa only [mul_one] using hbw ω
  · simpa only [mul_zero, norm_zero] using hD

end BCCK.BallSurvivalIntegralLimit
