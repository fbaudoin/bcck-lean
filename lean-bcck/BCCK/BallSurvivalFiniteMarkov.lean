module

public import BCCK.BallSurvivalIntegralLimit
public import BCCK.FiniteGridHeatMarkov

/-! # Actual original Markov transport of finite survival/core cutoffs

The finite product is represented by actual bounded continuous observations on
the PROVED positive time grid, including the core factor at the original horizon.
Its genuine original starting-law average is continuous and uniformly bounded.
No future-path Markov premise or candidate transition law is introduced.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.BallSurvivalFiniteMarkov
variable {X Ω : Type*} [MetricSpace X]

/-- Original radial collar at each grid time, with the core collar only at the true endpoint. -/
def observations (z : X) (R ρ : ℝ) (h : ℝ≥0) (m : ℕ) (u : ℝ≥0) : X →ᵇ ℝ :=
  BallSurvivalCutoff.observable z R m *
    (if u = h then BallSurvivalCutoff.observable z ρ m else 1)

/-- The literal finite survival/core cutoff is EXACTLY the actual grid-observation product. -/
theorem finiteValue_grid (B : ℝ≥0 → Ω → X) (z : X) (R ρ : ℝ) (h : ℝ≥0)
    (hh : 0 < h) (T : ℝ≥0) (m n : ℕ) (ω : Ω) :
    BallSurvivalIntegralLimit.finiteValue B z R ρ h hh T m n ω =
      ∏ u ∈ DensePositiveTimeGrid.grid h hh n, observations z R ρ h m u (B (T + u) ω) := by
  have hpoint (u : ℝ≥0) : observations z R ρ h m u (B (T + u) ω) =
      BallSurvivalCutoff.value z R m (B (T + u) ω) *
        (if u = h then BallSurvivalCutoff.value z ρ m (B (T + u) ω) else 1) := by
    by_cases hu : u = h <;> simp [observations, hu, BallSurvivalCutoff.observable]
  simp_rw [hpoint]
  rw [BallSurvivalIntegralLimit.finiteValue, BallSurvivalGrid.product_toReal,
    Finset.prod_mul_distrib]
  congr 1
  simp [DensePositiveTimeGrid.horizon_mem h hh n]

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [mΩ : MeasurableSpace Ω]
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

/-- The ACTUAL original starting-law average of the literal finite survival/core cutoff. -/
def average (m n : ℕ) (x : X) : ℝ :=
  ∫ ω, BallSurvivalIntegralLimit.finiteValue B z R ρ h hh 0 m n ω ∂P x

include hB hp hn hlaw hadapt hsmp in
/-- The ORIGINAL heat/state SMP derives the literal finite survival/core transport formula. -/
theorem integral_product (m n : ℕ) (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * BallSurvivalIntegralLimit.finiteValue B z R ρ h hh T m n ω ∂P x) =
      ∫ ω, w ω * average P B z R ρ h hh m n (B T ω) ∂P x := by
  have he := FiniteGridHeatMarkov.integral_product μ p P B hB hp hn hlaw ℱ hadapt hsmp
    (observations z R ρ h m) (DensePositiveTimeGrid.grid h hh n)
    (DensePositiveTimeGrid.positive h hh n) x T w hw D hD hbw
  simpa only [finiteValue_grid, average, zero_add] using he

include hB hp hn hlaw hadapt hsmp in
/-- The ACTUAL finite original-law average is continuous, DERIVED from genuine heat averages. -/
theorem continuous_average (m n : ℕ) : Continuous (average P B z R ρ h hh m n) := by
  let S := DensePositiveTimeGrid.grid h hh n
  let f := observations z R ρ h m
  let L := FiniteGridHeatMarkov.steps f 0 S.sort
  have he : average P B z R ρ h hh m n =
      fun x ↦ HeatCylinderMarkov.backward μ p P B hB hp hn hlaw L x := by
    funext x
    rw [HeatCylinderMarkov.backward_eq_expectation μ p P B hB hp hn hlaw ℱ hadapt hsmp L x]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    rw [FiniteGridHeatMarkov.sample_grid B f S (DensePositiveTimeGrid.positive h hh n)]
    simpa only [zero_add, S, f] using finiteValue_grid B z R ρ h hh 0 m n ω
  rw [he]
  exact (HeatCylinderMarkov.backward μ p P B hB hp hn hlaw L).continuous

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Every actual finite original-law average retains the uniform bound one. -/
theorem norm_average_le (m n : ℕ) (x : X) : ‖average P B z R ρ h hh m n x‖ ≤ 1 := by
  have hb : ∀ ω, ‖BallSurvivalIntegralLimit.finiteValue B z R ρ h hh 0 m n ω‖ ≤ 1 := by
    intro ω
    rw [Real.norm_of_nonneg (BallSurvivalIntegralLimit.finiteValue_mem B z R ρ h hh 0 m n ω).1]
    exact (BallSurvivalIntegralLimit.finiteValue_mem B z R ρ h hh 0 m n ω).2
  simpa only [average, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x) (Eventually.of_forall hb)

end BCCK.BallSurvivalFiniteMarkov
