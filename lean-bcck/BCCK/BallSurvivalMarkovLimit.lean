module

public import BCCK.BallSurvivalFiniteMarkov

/-! # Genuine original Markov transport of strict survival and core return

Two actual dominated-convergence passages extend the PROVED original finite-grid
identities. Starting-law average measurability is DERIVED from continuous finite
averages and their actual limits. No path-SMP, future-survival kernel, completed
raw law or canonical killed semigroup is supplied as a premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallSurvivalMarkovLimit
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (z : X) (R ρ : ℝ) (h : ℝ≥0) (hh : 0 < h)

/-- Actual original starting-law inner cutoff average. -/
def innerAverage (m : ℕ) (x : X) : ℝ :=
  ∫ ω, BallSurvivalIntegralLimit.innerValue B z R ρ h hh 0 m ω ∂P x

/-- Actual original starting-law STRICT survival AND open-core return probability as an integral. -/
def targetAverage (x : X) : ℝ :=
  ∫ ω, BallSurvivalIntegralLimit.target B z R ρ h 0 ω ∂P x

include hB in
omit [SecondCountableTopology X] in
/-- The ACTUAL original finite averages converge to the actual original inner average. -/
theorem tendsto_innerAverage (m : ℕ) (x : X) :
    Tendsto (fun n ↦ BallSurvivalFiniteMarkov.average P B z R ρ h hh m n x) atTop
      (𝓝 (innerAverage P B z R ρ h hh m x)) := by
  have he := BallSurvivalIntegralLimit.tendsto_inner_integral B hB z R ρ h hh 0
    (P x) (fun _ ↦ 1) measurable_const 1 zero_le_one (fun _ ↦ by simp) m
  simpa only [one_mul, BallSurvivalFiniteMarkov.average, innerAverage] using he

include hB hp hn hlaw hadapt hsmp in
/-- Inner-average measurability is DERIVED from actual continuous original finite averages. -/
theorem measurable_innerAverage (m : ℕ) : Measurable (innerAverage P B z R ρ h hh m) :=
  measurable_of_tendsto_metrizable
    (fun n ↦ (BallSurvivalFiniteMarkov.continuous_average
      μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh m n).measurable)
    (tendsto_pi_nhds.mpr (fun x ↦ tendsto_innerAverage P B hB z R ρ h hh m x))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual original inner averages are bounded by one. -/
theorem norm_innerAverage_le (m : ℕ) (x : X) : ‖innerAverage P B z R ρ h hh m x‖ ≤ 1 := by
  have hb : ∀ ω, ‖BallSurvivalIntegralLimit.innerValue B z R ρ h hh 0 m ω‖ ≤ 1 := by
    intro ω
    rw [Real.norm_of_nonneg (BallSurvivalIntegralLimit.innerValue_mem B z R ρ h hh 0 m ω).1]
    exact (BallSurvivalIntegralLimit.innerValue_mem B z R ρ h hh 0 m ω).2
  simpa only [innerAverage, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x) (Eventually.of_forall hb)

include hB hp hn hlaw hadapt hsmp in
/-- FIRST actual Markov/DCT passage: original inner-grid limits transport through original laws. -/
theorem inner_integral_product (m : ℕ) (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * BallSurvivalIntegralLimit.innerValue B z R ρ h hh T m ω ∂P x) =
      ∫ ω, w ω * innerAverage P B z R ρ h hh m (B T ω) ∂P x := by
  have hwm := hw.mono (ℱ.le T) le_rfl
  have hL := BallSurvivalIntegralLimit.tendsto_inner_integral B hB z R ρ h hh T
    (P x) w hwm D hD hbw m
  have hR : Tendsto (fun n ↦ ∫ ω, w ω *
      BallSurvivalFiniteMarkov.average P B z R ρ h hh m n (B T ω) ∂P x) atTop
      (𝓝 (∫ ω, w ω * innerAverage P B z R ρ h hh m (B T ω) ∂P x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ D)
    · intro n
      have hmeas := hwm.mul ((BallSurvivalFiniteMarkov.continuous_average
        μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh m n).measurable.comp (hB T))
      exact hmeas.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply Eventually.of_forall
      intro ω
      rw [norm_mul]
      exact (mul_le_mul (hbw ω) (BallSurvivalFiniteMarkov.norm_average_le
        P B z R ρ h hh m n (B T ω)) (norm_nonneg _) hD).trans_eq (mul_one D)
    · exact Eventually.of_forall (fun ω ↦ tendsto_const_nhds.mul
        (tendsto_innerAverage P B hB z R ρ h hh m (B T ω)))
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall (fun n ↦
    (BallSurvivalFiniteMarkov.integral_product μ p P B hB hp hn hlaw ℱ hadapt hsmp
      z R ρ h hh m n x T w hw D hD hbw).symm)))

variable (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun u : ℝ≥0 ↦ B u ω))

include hB hc in
omit [SecondCountableTopology X] in
/-- The actual original inner averages converge to true strict-survival/return averages. -/
theorem tendsto_targetAverage (x : X) :
    Tendsto (fun m ↦ innerAverage P B z R ρ h hh m x) atTop
      (𝓝 (targetAverage P B z R ρ h x)) := by
  have he := BallSurvivalIntegralLimit.tendsto_target_integral B hB z R ρ h hh 0
    (P x) (fun _ ↦ 1) measurable_const 1 zero_le_one (fun _ ↦ by simp) (hc x)
  simpa only [one_mul, innerAverage, targetAverage] using he

include hB hp hn hlaw hadapt hsmp hc hh in
/-- The ORIGINAL future-survival probability is genuinely measurable, DERIVED by both limits. -/
theorem measurable_targetAverage : Measurable (targetAverage P B z R ρ h) :=
  measurable_of_tendsto_metrizable
    (fun m ↦ measurable_innerAverage μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh m)
    (tendsto_pi_nhds.mpr (fun x ↦ tendsto_targetAverage P B hB z R ρ h hh hc x))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual original future-survival average is bounded by one. -/
theorem norm_targetAverage_le (x : X) : ‖targetAverage P B z R ρ h x‖ ≤ 1 := by
  have hb : ∀ ω, ‖BallSurvivalIntegralLimit.target B z R ρ h 0 ω‖ ≤ 1 := by
    intro ω
    unfold BallSurvivalIntegralLimit.target
    split_ifs <;> norm_num
  simpa only [targetAverage, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x) (Eventually.of_forall hb)

include hB hp hn hlaw hadapt hsmp hc hh in
/-- TWO DERIVED LIMITS give genuine original STRICT future-survival/return Markov transport. -/
theorem integral_product (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    Integrable (fun ω ↦ w ω * BallSurvivalIntegralLimit.target B z R ρ h T ω) (P x) ∧
    Integrable (fun ω ↦ w ω * targetAverage P B z R ρ h (B T ω)) (P x) ∧
    (∫ ω, w ω * BallSurvivalIntegralLimit.target B z R ρ h T ω ∂P x) =
      ∫ ω, w ω * targetAverage P B z R ρ h (B T ω) ∂P x := by
  have hwm := hw.mono (ℱ.le T) le_rfl
  have hm := measurable_targetAverage μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh hc
  have hib : ∀ ω, ‖w ω * targetAverage P B z R ρ h (B T ω)‖ ≤ D := by
    intro ω
    rw [norm_mul]
    exact (mul_le_mul (hbw ω) (norm_targetAverage_le P B z R ρ h (B T ω))
      (norm_nonneg _) hD).trans_eq (mul_one D)
  refine ⟨BallSurvivalIntegralLimit.integrable_target B hB z R ρ h hh T
    (P x) w hwm D hD hbw (hc x),
    Integrable.of_bound (hwm.mul (hm.comp (hB T))).aestronglyMeasurable D
      (Eventually.of_forall hib), ?_⟩
  have hL := BallSurvivalIntegralLimit.tendsto_target_integral B hB z R ρ h hh T
    (P x) w hwm D hD hbw (hc x)
  have hR : Tendsto (fun m ↦ ∫ ω, w ω * innerAverage P B z R ρ h hh m (B T ω) ∂P x) atTop
      (𝓝 (∫ ω, w ω * targetAverage P B z R ρ h (B T ω) ∂P x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ D)
    · intro m
      exact (hwm.mul ((measurable_innerAverage μ p P B hB hp hn hlaw ℱ hadapt hsmp
        z R ρ h hh m).comp (hB T))).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      apply Eventually.of_forall
      intro ω
      rw [norm_mul]
      exact (mul_le_mul (hbw ω) (norm_innerAverage_le P B z R ρ h hh m (B T ω))
        (norm_nonneg _) hD).trans_eq (mul_one D)
    · exact Eventually.of_forall (fun ω ↦ tendsto_const_nhds.mul
        (tendsto_targetAverage P B hB z R ρ h hh hc (B T ω)))
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall (fun m ↦
    (inner_integral_product μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh
      m x T w hw D hD hbw).symm)))

end BCCK.BallSurvivalMarkovLimit
