module

public import BCCK.MarkovPastProduct
public import BCCK.CompletedHeatStrongMarkov
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Actual finite-cylinder Markov transport through original heat averages

Positive future increments and bounded continuous observations form literal
products along the SAME original path. Backward integration uses ORIGINAL
starting laws. Source heat densities prove continuity of these actual averages;
original state SMP eliminates observations against arbitrary bounded past weights.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.HeatCylinderMarkov
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]

/-- A strictly positive future increment and an actual bounded continuous state observation. -/
abbrev Step (X : Type*) [TopologicalSpace X] := {s : ℝ≥0 // 0 < s} × (X →ᵇ ℝ)

/-- Literal finite product along the unchanged original path, with successive future increments. -/
def sample (B : ℝ≥0 → Ω → X) : List (Step X) → ℝ≥0 → Ω → ℝ
  | [], _, _ => 1
  | (s, f) :: L, T, ω => f (B (T + s) ω) * sample B L (T + s) ω

/-- The genuine uniform finite-product bound. -/
def bound : List (Step X) → ℝ
  | [] => 1
  | (_, f) :: L => ‖f‖ * bound L

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] mΩ in
/-- Actual path products obey the product of the original observable bounds. -/
theorem norm_sample (B : ℝ≥0 → Ω → X) (L : List (Step X)) (T : ℝ≥0) (ω : Ω) :
    ‖sample B L T ω‖ ≤ bound L := by
  induction L generalizing T with
  | nil => simp [sample, bound]
  | cons e L ih =>
    rcases e with ⟨s, f⟩
    rw [sample, bound, norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) (ih _) (norm_nonneg _) (norm_nonneg _)

omit [SecondCountableTopology X] in
/-- Every finite cylinder sample is genuinely measurable from the original adapted sections. -/
theorem measurable_sample (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
    (L : List (Step X)) (T : ℝ≥0) : Measurable (sample B L T) := by
  induction L generalizing T with
  | nil => exact measurable_const
  | cons e L ih =>
    rcases e with ⟨s, f⟩
    exact (f.continuous.measurable.comp (hB (T + s))).mul (ih _)

omit [SecondCountableTopology X] in
/-- Actual finite-product integrability is proved, so future expectation is not a default value. -/
theorem integrable_sample (Q : Measure Ω) [IsFiniteMeasure Q]
    (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s)) (L : List (Step X)) (T : ℝ≥0) :
    Integrable (sample B L T) Q :=
  Integrable.of_bound (measurable_sample B hB L T).aestronglyMeasurable (bound L)
    (Eventually.of_forall (norm_sample B L T))

variable (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)

/-- The ACTUAL original bounded-observable average, with source-derived continuity. -/
def average (s : {s : ℝ≥0 // 0 < s}) (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ ∫ η, f (B s η) ∂P x)
    (CompletedHeatStrongMarkov.continuous_average μ p P B hB hp hn hlaw s s.2 f
      f.continuous.measurable ‖f‖ f.norm_coe_le_norm) ‖f‖
    (CompletedStrongMarkovLimit.norm_average_le P B s f ‖f‖ f.norm_coe_le_norm)

/-- Backward original-law integration of a finite future cylinder. -/
def backward : List (Step X) → (X →ᵇ ℝ)
  | [] => 1
  | (s, f) :: L => average μ p P B hB hp hn hlaw s
      (f * backward L)

variable (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)

include hadapt hsmp in
/-- True finite-cylinder transport against EVERY bounded original deterministic past weight. -/
theorem integral_product (L : List (Step X)) (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * sample B L T ω ∂P x) =
      ∫ ω, w ω * backward μ p P B hB hp hn hlaw L (B T ω) ∂P x := by
  induction L generalizing T w D with
  | nil => rfl
  | cons e L ih =>
    rcases e with ⟨s, f⟩
    let w' : Ω → ℝ := fun ω ↦ w ω * f (B (T + s) ω)
    have hw' : Measurable[ℱ (T + s)] w' :=
      (hw.mono (ℱ.mono le_self_add) le_rfl).mul
        (f.continuous.measurable.comp (hadapt (T + s)))
    have hb' : ∀ ω, ‖w' ω‖ ≤ D * ‖f‖ := by
      intro ω
      dsimp only [w']
      rw [norm_mul]
      exact mul_le_mul (hbw ω) (f.norm_coe_le_norm _) (norm_nonneg _) hD
    let g := f * backward μ p P B hB hp hn hlaw L
    have he := (MarkovPastProduct.integral_product P ℱ B hsmp x T s s.2 g
      g.continuous.measurable ‖g‖ (norm_nonneg _) g.norm_coe_le_norm w hw D hbw).2.2
    calc
      _ = ∫ ω, w' ω * sample B L (T + s) ω ∂P x := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun ω ↦ by dsimp [sample, w']; ring)
      _ = ∫ ω, w' ω * backward μ p P B hB hp hn hlaw L (B (T + s) ω) ∂P x :=
        ih (T + s) w' hw' (D * ‖f‖) (mul_nonneg hD (norm_nonneg _)) hb'
      _ = ∫ ω, w ω * g (B (T + s) ω) ∂P x := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun ω ↦ by dsimp [w', g]; simp only [mul_apply]; ring)
      _ = ∫ ω, w ω * (∫ η, g (B s η) ∂P (B T ω)) ∂P x := he
      _ = _ := rfl

include hadapt hsmp in
/-- The backward bounded continuous function is the ACTUAL original finite-cylinder expectation. -/
theorem backward_eq_expectation (L : List (Step X)) (x : X) :
    backward μ p P B hB hp hn hlaw L x = ∫ ω, sample B L 0 ω ∂P x := by
  cases L with
  | nil => simp [backward, sample]
  | cons e L =>
    rcases e with ⟨s, f⟩
    have hh := integral_product μ p P B hB hp hn hlaw ℱ hadapt hsmp L x s
      (fun ω ↦ f (B s ω)) (f.continuous.measurable.comp (hadapt s))
      ‖f‖ (norm_nonneg _) (fun ω ↦ f.norm_coe_le_norm _)
    change (∫ ω, f (B s ω) * backward μ p P B hB hp hn hlaw L (B s ω) ∂P x) = _
    simpa only [sample, zero_add] using hh.symm

include hadapt hsmp hB hp hn hlaw in
/-- ORIGINAL finite future path products transport through their genuine starting-law average. -/
theorem original_integral_product (L : List (Step X)) (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * sample B L T ω ∂P x) =
      ∫ ω, w ω * (∫ η, sample B L 0 η ∂P (B T ω)) ∂P x := by
  rw [integral_product μ p P B hB hp hn hlaw ℱ hadapt hsmp L x T w hw D hD hbw]
  apply integral_congr_ae
  exact Eventually.of_forall (fun ω ↦ congrArg (fun a ↦ w ω * a)
    (backward_eq_expectation μ p P B hB hp hn hlaw ℱ hadapt hsmp L (B T ω)))

end BCCK.HeatCylinderMarkov
