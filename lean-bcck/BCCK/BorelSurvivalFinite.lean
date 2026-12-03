module

public import BCCK.FiniteGridBorelTerminal
public import BCCK.BorelSurvivalIntegral
public import BCCK.BallSurvivalFiniteMarkov

/-! # Actual finite survival cutoffs with arbitrary bounded Borel endpoints

The exact original finite-grid Borel transport gives continuous starting-law averages and
original past-weighted identities before either path limit.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.BorelSurvivalFinite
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

def average (m n : ℕ) (x : X) : ℝ :=
  ∫ ω, BorelSurvivalIntegral.finiteValue B z R h hh 0 f m n ω ∂P x

include hB hp hn hlaw hadapt hsmp hf hC hb in
theorem continuous_average (m n : ℕ) : Continuous (average P B z R h hh f m n) := by
  have he := FiniteGridBorelTerminal.continuous_grid_average μ p P B hB hp hn hlaw
    ℱ hadapt hsmp (BallSurvivalFiniteMarkov.observations z R R h m) f hf C hC hb
    (DensePositiveTimeGrid.grid h hh n) h hh
    (fun u hu ↦ ⟨DensePositiveTimeGrid.positive h hh n u hu,
      DensePositiveTimeGrid.le_horizon h hh n u hu⟩)
    (DensePositiveTimeGrid.horizon_mem h hh n)
  change Continuous (fun x ↦ ∫ ω, BorelSurvivalIntegral.finiteValue B z R h hh 0 f m n ω ∂P x)
  simpa only [BorelSurvivalIntegral.finiteValue,
    BallSurvivalFiniteMarkov.finiteValue_grid, zero_add] using he

include hB hp hn hlaw hadapt hsmp hf hC hb in
theorem integral_product (m n : ℕ) (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * BorelSurvivalIntegral.finiteValue B z R h hh T f m n ω ∂P x) =
      ∫ ω, w ω * average P B z R h hh f m n (B T ω) ∂P x := by
  have he := FiniteGridBorelTerminal.integral_grid_product μ p P B hB hp hn hlaw
    ℱ hadapt hsmp (BallSurvivalFiniteMarkov.observations z R R h m) f hf C hC hb
    (DensePositiveTimeGrid.grid h hh n) h hh
    (fun u hu ↦ ⟨DensePositiveTimeGrid.positive h hh n u hu,
      DensePositiveTimeGrid.le_horizon h hh n u hu⟩)
    (DensePositiveTimeGrid.horizon_mem h hh n) x T w hw D hD hbw
  simpa only [average, BorelSurvivalIntegral.finiteValue,
    BallSurvivalFiniteMarkov.finiteValue_grid, zero_add] using he.2.2

include hb in
omit hC [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_average_le (m n : ℕ) (x : X) : ‖average P B z R h hh f m n x‖ ≤ C := by
  have hb' : ∀ ω, ‖BorelSurvivalIntegral.finiteValue B z R h hh 0 f m n ω‖ ≤ C := by
    intro ω
    rw [BorelSurvivalIntegral.finiteValue, norm_mul,
      Real.norm_of_nonneg (BallSurvivalIntegralLimit.finiteValue_mem B z R R h hh 0 m n ω).1]
    exact (mul_le_mul (BallSurvivalIntegralLimit.finiteValue_mem B z R R h hh 0 m n ω).2
      (hb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  simpa only [average, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x) (Eventually.of_forall hb')

end BCCK.BorelSurvivalFinite
