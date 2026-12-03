module

public import BCCK.BorelSurvivalFinite

/-! # Actual bounded Borel future-survival transport

Two derived original-law limits give measurable starting-point averages and genuine
bounded-past transport for signed bounded Borel terminal observations. Neither a
measurable family of starting laws nor a future-path Markov formula is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BorelSurvivalMarkov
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
  (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h)
  (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)

def innerAverage (m : ℕ) (x : X) : ℝ :=
  ∫ ω, BorelSurvivalIntegral.innerValue B z R h hh 0 f m ω ∂P x

def targetAverage (x : X) : ℝ :=
  ∫ ω, BorelSurvivalIntegral.target B z R h 0 f ω ∂P x

include hB hf hC hb in
omit [SecondCountableTopology X] in
theorem tendsto_innerAverage (m : ℕ) (x : X) :
    Tendsto (fun n ↦ BorelSurvivalFinite.average P B z R h hh f m n x) atTop
      (𝓝 (innerAverage P B z R h hh f m x)) := by
  have he := BorelSurvivalIntegral.tendsto_inner_integral B hB z R h hh 0 f hf C hC hb
    (P x) (fun _ ↦ 1) measurable_const 1 zero_le_one (fun _ ↦ by simp) m
  simpa only [one_mul, BorelSurvivalFinite.average, innerAverage] using he

include hB hp hn hlaw hadapt hsmp hf hC hb in
theorem measurable_innerAverage (m : ℕ) : Measurable (innerAverage P B z R h hh f m) :=
  measurable_of_tendsto_metrizable
    (fun n ↦ (BorelSurvivalFinite.continuous_average μ p P B hB hp hn hlaw ℱ hadapt hsmp
      z R h hh f hf C hC hb m n).measurable)
    (tendsto_pi_nhds.mpr (fun x ↦ tendsto_innerAverage P B hB z R h hh f hf C hC hb m x))

include hb in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_innerAverage_le (m : ℕ) (x : X) : ‖innerAverage P B z R h hh f m x‖ ≤ C := by
  have hb' : ∀ ω, ‖BorelSurvivalIntegral.innerValue B z R h hh 0 f m ω‖ ≤ C := by
    intro ω
    rw [BorelSurvivalIntegral.innerValue, norm_mul,
      Real.norm_of_nonneg (BallSurvivalIntegralLimit.innerValue_mem B z R R h hh 0 m ω).1]
    exact (mul_le_mul (BallSurvivalIntegralLimit.innerValue_mem B z R R h hh 0 m ω).2
      (hb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  simpa only [innerAverage, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x) (Eventually.of_forall hb')

variable (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun u : ℝ≥0 ↦ B u ω))

include hB hf hC hb hc in
omit [SecondCountableTopology X] in
theorem tendsto_targetAverage (x : X) :
    Tendsto (fun m ↦ innerAverage P B z R h hh f m x) atTop
      (𝓝 (targetAverage P B z R h f x)) := by
  have he := BorelSurvivalIntegral.tendsto_target_integral B hB z R h hh 0 f hf C hC hb
    (P x) (fun _ ↦ 1) measurable_const 1 zero_le_one (fun _ ↦ by simp) (hc x)
  simpa only [one_mul, innerAverage, targetAverage] using he

include hB hp hn hlaw hadapt hsmp hf hC hb hc hh in
theorem measurable_targetAverage : Measurable (targetAverage P B z R h f) :=
  measurable_of_tendsto_metrizable
    (fun m ↦ measurable_innerAverage μ p P B hB hp hn hlaw ℱ hadapt hsmp
      z R h hh f hf C hC hb m)
    (tendsto_pi_nhds.mpr (fun x ↦ tendsto_targetAverage P B hB z R h hh f hf C hC hb hc x))

include hC hb in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_targetAverage_le (x : X) : ‖targetAverage P B z R h f x‖ ≤ C := by
  have hb' : ∀ ω, ‖BorelSurvivalIntegral.target B z R h 0 f ω‖ ≤ C := by
    intro ω
    unfold BorelSurvivalIntegral.target
    split_ifs
    · exact hb _
    · simpa only [norm_zero] using hC
  simpa only [targetAverage, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x) (Eventually.of_forall hb')

include hB hp hn hlaw hadapt hsmp hf hC hb in
theorem inner_integral_product (m : ℕ) (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * BorelSurvivalIntegral.innerValue B z R h hh T f m ω ∂P x) =
      ∫ ω, w ω * innerAverage P B z R h hh f m (B T ω) ∂P x := by
  have hwm := hw.mono (ℱ.le T) le_rfl
  have hL := BorelSurvivalIntegral.tendsto_inner_integral B hB z R h hh T f hf C hC hb
    (P x) w hwm D hD hbw m
  have hR : Tendsto (fun n ↦ ∫ ω, w ω *
      BorelSurvivalFinite.average P B z R h hh f m n (B T ω) ∂P x) atTop
      (𝓝 (∫ ω, w ω * innerAverage P B z R h hh f m (B T ω) ∂P x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ D * C)
    · intro n
      have hmeas := hwm.mul ((BorelSurvivalFinite.continuous_average
        μ p P B hB hp hn hlaw ℱ hadapt hsmp z R h hh f hf C hC hb m n).measurable.comp (hB T))
      exact hmeas.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply Eventually.of_forall
      intro ω
      rw [norm_mul]
      exact mul_le_mul (hbw ω) (BorelSurvivalFinite.norm_average_le
        P B z R h hh f C hb m n (B T ω)) (norm_nonneg _) hD
    · exact Eventually.of_forall (fun ω ↦ tendsto_const_nhds.mul
        (tendsto_innerAverage P B hB z R h hh f hf C hC hb m (B T ω)))
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall (fun n ↦
    (BorelSurvivalFinite.integral_product μ p P B hB hp hn hlaw ℱ hadapt hsmp
      z R h hh f hf C hC hb m n x T w hw D hD hbw).symm)))

include hB hp hn hlaw hadapt hsmp hf hC hb hc hh in
theorem integral_product (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    Integrable (fun ω ↦ w ω * BorelSurvivalIntegral.target B z R h T f ω) (P x) ∧
    Integrable (fun ω ↦ w ω * targetAverage P B z R h f (B T ω)) (P x) ∧
    (∫ ω, w ω * BorelSurvivalIntegral.target B z R h T f ω ∂P x) =
      ∫ ω, w ω * targetAverage P B z R h f (B T ω) ∂P x := by
  have hwm := hw.mono (ℱ.le T) le_rfl
  have hm := measurable_targetAverage μ p P B hB hp hn hlaw ℱ hadapt hsmp
    z R h hh f hf C hC hb hc
  have hib : ∀ ω, ‖w ω * targetAverage P B z R h f (B T ω)‖ ≤ D * C := by
    intro ω
    rw [norm_mul]
    exact mul_le_mul (hbw ω) (norm_targetAverage_le P B z R h f C hC hb (B T ω))
      (norm_nonneg _) hD
  refine ⟨BorelSurvivalIntegral.integrable_target B hB z R h hh T f hf C hC hb
    (P x) w hwm D hD hbw (hc x),
    Integrable.of_bound (hwm.mul (hm.comp (hB T))).aestronglyMeasurable (D * C)
      (Eventually.of_forall hib), ?_⟩
  have hL := BorelSurvivalIntegral.tendsto_target_integral B hB z R h hh T f hf C hC hb
    (P x) w hwm D hD hbw (hc x)
  have hR : Tendsto (fun m ↦ ∫ ω, w ω * innerAverage P B z R h hh f m (B T ω) ∂P x) atTop
      (𝓝 (∫ ω, w ω * targetAverage P B z R h f (B T ω) ∂P x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ D * C)
    · intro m
      exact (hwm.mul ((measurable_innerAverage μ p P B hB hp hn hlaw ℱ hadapt hsmp
        z R h hh f hf C hC hb m).comp (hB T))).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      apply Eventually.of_forall
      intro ω
      rw [norm_mul]
      exact mul_le_mul (hbw ω) (norm_innerAverage_le P B z R h hh f C hb m (B T ω))
        (norm_nonneg _) hD
    · exact Eventually.of_forall (fun ω ↦ tendsto_const_nhds.mul
        (tendsto_targetAverage P B hB z R h hh f hf C hC hb hc (B T ω)))
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall (fun m ↦
    (inner_integral_product μ p P B hB hp hn hlaw ℱ hadapt hsmp
      z R h hh f hf C hC hb m x T w hw D hD hbw).symm)))

end BCCK.BorelSurvivalMarkov
