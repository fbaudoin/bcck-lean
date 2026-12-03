module

public import BCCK.FiniteCollarExpectation

/-! # FiniteCollarPath foundations

Actual original finite path products, including their terminal observable, are
identified with the proved original-law backward averages. The last observable
is folded into the last strictly positive step, with no invented zero heat step.
Both the finite cylinder and its expectation are genuinely integrable; original
finite state SMP is invoked through its proved cylinder transport.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.FiniteCollarPath
variable {X Ω : Type*} [MetricSpace X]
  (z : X) (R : ℝ) (m : ℕ)
local notation "χ" => BallSurvivalCutoff.observable z R m

def sample (B : ℝ≥0 → Ω → X) (g : X →ᵇ ℝ) :
    List {s : ℝ≥0 // 0 < s} → ℝ≥0 → Ω → ℝ
  | [], T, ω => g (B T ω)
  | s :: L, T, ω => χ (B (T + s) ω) * sample B g L (T + s) ω

/-- The final observation contains the actual terminal function; no extra zero increment. -/
def steps (g : X →ᵇ ℝ) : List {s : ℝ≥0 // 0 < s} → List (HeatCylinderMarkov.Step X)
  | [] => []
  | [s] => [(s, χ * g)]
  | s :: t :: L => (s, χ) :: steps g (t :: L)

theorem sample_steps (B : ℝ≥0 → Ω → X) (g : X →ᵇ ℝ)
    (L : List {s : ℝ≥0 // 0 < s}) (hL : L ≠ []) (T : ℝ≥0) (ω : Ω) :
    HeatCylinderMarkov.sample B (steps z R m g L) T ω = sample z R m B g L T ω := by
  induction L generalizing T with
  | nil => exact (hL rfl).elim
  | cons s L ih =>
    cases L with
    | nil => simp [steps, sample, HeatCylinderMarkov.sample]
    | cons t L =>
      change χ (B (T+s) ω) * HeatCylinderMarkov.sample B (steps z R m g (t :: L)) (T+s) ω = _
      rw [ih (by simp)]
      rfl

variable [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]
  [SecondCountableTopology X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
  (hpcont : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)

/-- Literal backward averages agree with the actual finite cylinder from the last-observation construction. -/
theorem backward_steps (g : X →ᵇ ℝ) (L : List {s : ℝ≥0 // 0 < s}) (hL : L ≠ []) :
    FiniteCollarExpectation.backward μ p hn P B hB hpcont hlaw z R m g L =
      χ * HeatCylinderMarkov.backward μ p P B hB hpcont hn hlaw (steps z R m g L) := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons s L ih =>
    cases L with
    | nil => simp [steps, FiniteCollarExpectation.backward, HeatCylinderMarkov.backward]
    | cons t L =>
      change χ * HeatCylinderMarkov.average μ p P B hB hpcont hn hlaw s
        (FiniteCollarExpectation.backward μ p hn P B hB hpcont hlaw z R m g (t :: L)) = _
      rw [ih (by simp)]
      rfl

include hB in
omit [SecondCountableTopology X] in
theorem integrable_sample (g : X →ᵇ ℝ) (L : List {s : ℝ≥0 // 0 < s})
    (hL : L ≠ []) (x : X) (T : ℝ≥0) : Integrable (sample z R m B g L T) (P x) :=
  (HeatCylinderMarkov.integrable_sample (P x) B hB (steps z R m g L) T).congr
    (Eventually.of_forall (sample_steps z R m B g L hL T))

variable (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
include hadapt hsmp in
/-- The ORIGINAL path expectation, not a supplied finite-dimensional distribution. -/
theorem backward_eq_expectation (g : X →ᵇ ℝ) (L : List {s : ℝ≥0 // 0 < s})
    (hL : L ≠ []) (x : X) :
    FiniteCollarExpectation.backward μ p hn P B hB hpcont hlaw z R m g L x =
      χ x * (∫ ω, sample z R m B g L 0 ω ∂P x) := by
  rw [backward_steps z R m μ p hn P B hB hpcont hlaw g L hL]
  change χ x * HeatCylinderMarkov.backward μ p P B hB hpcont hn hlaw (steps z R m g L) x = _
  rw [HeatCylinderMarkov.backward_eq_expectation μ p P B hB hpcont hn hlaw ℱ hadapt hsmp]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (sample_steps z R m B g L hL 0)

end BCCK.FiniteCollarPath
