module

public import BCCK.HeatCylinderMarkov

/-! # Genuine original cylinder transport with an arbitrary bounded Borel terminal value

The terminal observable need not be continuous. Its ACTUAL positive-time
original-law average is continuous by the already proved heat-density argument.
Original state SMP and conditional pullout then derive the entire finite future
product identity. Both sides are genuinely integrable; no measurable family of
starting laws, killed kernel or future-path Markov formula is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.HeatBorelTerminal
variable {X Ω : Type*} [MetricSpace X]

/-- Literal original positive-increment observations followed by the original terminal value. -/
def sample (B : ℝ≥0 → Ω → X) (u : ℝ≥0) (f : X → ℝ) :
    List (HeatCylinderMarkov.Step X) → ℝ≥0 → Ω → ℝ
  | [], T, ω => f (B (T + u) ω)
  | (s, g) :: L, T, ω => g (B (T + s) ω) * sample B u f L (T + s) ω

/-- The ACTUAL finite sample obeys the original terminal bound times the prefix bounds. -/
theorem norm_sample (B : ℝ≥0 → Ω → X) (u : ℝ≥0) (f : X → ℝ) (C : ℝ)
    (hb : ∀ y, ‖f y‖ ≤ C) (L : List (HeatCylinderMarkov.Step X)) (T : ℝ≥0) (ω : Ω) :
    ‖sample B u f L T ω‖ ≤ C * HeatCylinderMarkov.bound L := by
  induction L generalizing T with
  | nil => simpa only [sample, HeatCylinderMarkov.bound, mul_one] using hb (B (T + u) ω)
  | cons e L ih =>
    rcases e with ⟨s, g⟩
    rw [sample, norm_mul, HeatCylinderMarkov.bound]
    calc
      _ ≤ ‖g‖ * (C * HeatCylinderMarkov.bound L) :=
        mul_le_mul (g.norm_coe_le_norm _) (ih _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring

variable [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- Finite original samples are measurable even for a Borel, discontinuous terminal value. -/
theorem measurable_sample (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
    (u : ℝ≥0) (f : X → ℝ) (hf : Measurable f) (L : List (HeatCylinderMarkov.Step X))
    (T : ℝ≥0) : Measurable (sample B u f L T) := by
  induction L generalizing T with
  | nil => exact hf.comp (hB (T + u))
  | cons e L ih =>
    rcases e with ⟨s, g⟩
    exact (g.continuous.measurable.comp (hB (T + s))).mul (ih _)

/-- Genuine original finite-law integrability precedes every terminal expectation. -/
theorem integrable_sample (Q : Measure Ω) [IsFiniteMeasure Q] (B : ℝ≥0 → Ω → X)
    (hB : ∀ s, Measurable (B s)) (u : ℝ≥0) (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) (L : List (HeatCylinderMarkov.Step X)) (T : ℝ≥0) :
    Integrable (sample B u f L T) Q :=
  Integrable.of_bound (measurable_sample B hB u f hf L T).aestronglyMeasurable
    (C * HeatCylinderMarkov.bound L) (Eventually.of_forall (norm_sample B u f C hb L T))

variable [SecondCountableTopology X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (u : {u : ℝ≥0 // 0 < u}) (f : X → ℝ) (hf : Measurable f)
  (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C)

/-- ACTUAL original positive-time average of the bounded BOREL terminal observable. -/
def terminalAverage : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ∫ ω, f (B u ω) ∂P x)
    (CompletedHeatStrongMarkov.continuous_average μ p P B hB hp hn hlaw u u.2 f hf C hb) C
    (CompletedStrongMarkovLimit.norm_average_le P B u f C hb)

/-- Original-law backward integration, using positive-time smoothing at the terminal step. -/
def backward : List (HeatCylinderMarkov.Step X) → (X →ᵇ ℝ)
  | [] => terminalAverage μ p P B hB hp hn hlaw u f hf C hb
  | (s, g) :: L => HeatCylinderMarkov.average μ p P B hB hp hn hlaw s
      (g * backward L)

variable (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (hC : 0 ≤ C)

include hadapt hsmp hC in
/-- Original state SMP derives terminal-Borel cylinder transport against bounded past weights. -/
theorem integral_product (L : List (HeatCylinderMarkov.Step X)) (x : X) (T : ℝ≥0)
    (w : Ω → ℝ) (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * sample B u f L T ω ∂P x) =
      ∫ ω, w ω * backward μ p P B hB hp hn hlaw u f hf C hb L (B T ω) ∂P x := by
  induction L generalizing T w D with
  | nil => exact (MarkovPastProduct.integral_product P ℱ B hsmp x T u u.2 f hf C hC hb
      w hw D hbw).2.2
  | cons e L ih =>
    rcases e with ⟨s, g⟩
    let w' : Ω → ℝ := fun ω ↦ w ω * g (B (T + s) ω)
    have hw' : Measurable[ℱ (T + s)] w' :=
      (hw.mono (ℱ.mono le_self_add) le_rfl).mul
        (g.continuous.measurable.comp (hadapt (T + s)))
    have hb' : ∀ ω, ‖w' ω‖ ≤ D * ‖g‖ := by
      intro ω
      dsimp only [w']
      rw [norm_mul]
      exact mul_le_mul (hbw ω) (g.norm_coe_le_norm _) (norm_nonneg _) hD
    let G := g * backward μ p P B hB hp hn hlaw u f hf C hb L
    have he := (MarkovPastProduct.integral_product P ℱ B hsmp x T s s.2 G
      G.continuous.measurable ‖G‖ (norm_nonneg _) G.norm_coe_le_norm w hw D hbw).2.2
    calc
      _ = ∫ ω, w' ω * sample B u f L (T + s) ω ∂P x := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun ω ↦ by dsimp [sample, w']; ring)
      _ = ∫ ω, w' ω * backward μ p P B hB hp hn hlaw u f hf C hb L (B (T + s) ω) ∂P x :=
        ih (T + s) w' hw' (D * ‖g‖) (mul_nonneg hD (norm_nonneg _)) hb'
      _ = ∫ ω, w ω * G (B (T + s) ω) ∂P x := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun ω ↦ by dsimp [w', G]; simp only [mul_apply]; ring)
      _ = ∫ ω, w ω * (∫ η, G (B s η) ∂P (B T ω)) ∂P x := he
      _ = _ := rfl

include hadapt hsmp hC in
/-- The backward value is the ACTUAL whole terminal-Borel expectation under each ORIGINAL law. -/
theorem backward_eq_expectation (L : List (HeatCylinderMarkov.Step X)) (x : X) :
    backward μ p P B hB hp hn hlaw u f hf C hb L x = ∫ ω, sample B u f L 0 ω ∂P x := by
  cases L with
  | nil =>
    change (∫ ω, f (B u ω) ∂P x) = ∫ ω, f (B (0 + u) ω) ∂P x
    rw [zero_add]
  | cons e L =>
    rcases e with ⟨s, g⟩
    have he := integral_product μ p P B hB hp hn hlaw u f hf C hb ℱ hadapt hsmp hC L x s
      (fun ω ↦ g (B s ω)) (g.continuous.measurable.comp (hadapt s))
      ‖g‖ (norm_nonneg _) (fun ω ↦ g.norm_coe_le_norm _)
    change (∫ ω, g (B s ω) * backward μ p P B hB hp hn hlaw u f hf C hb L (B s ω) ∂P x) = _
    simpa only [sample, zero_add] using he.symm

include hB hp hn hlaw hadapt hsmp hC hf hb in
/-- The ACTUAL terminal-Borel cylinder average is continuous, not supplied measurable. -/
theorem continuous_average (L : List (HeatCylinderMarkov.Step X)) :
    Continuous (fun x ↦ ∫ ω, sample B u f L 0 ω ∂P x) := by
  have he : (fun x ↦ ∫ ω, sample B u f L 0 ω ∂P x) =
      fun x ↦ backward μ p P B hB hp hn hlaw u f hf C hb L x := by
    funext x
    exact (backward_eq_expectation μ p P B hB hp hn hlaw u f hf C hb ℱ hadapt hsmp hC L x).symm
  rw [he]
  exact (backward μ p P B hB hp hn hlaw u f hf C hb L).continuous

include hB hp hn hlaw hadapt hsmp hC hf hb in
/-- Both original-law sides are INTEGRABLE and obey the actual terminal-Borel future identity. -/
theorem original_integral_product (L : List (HeatCylinderMarkov.Step X)) (x : X) (T : ℝ≥0)
    (w : Ω → ℝ) (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    Integrable (fun ω ↦ w ω * sample B u f L T ω) (P x) ∧
    Integrable (fun ω ↦ w ω * (∫ η, sample B u f L 0 η ∂P (B T ω))) (P x) ∧
    (∫ ω, w ω * sample B u f L T ω ∂P x) =
      ∫ ω, w ω * (∫ η, sample B u f L 0 η ∂P (B T ω)) ∂P x := by
  have hwm := hw.mono (ℱ.le T) le_rfl
  have hL := (integrable_sample (P x) B hB u f hf C hb L T).bdd_mul
    hwm.aestronglyMeasurable (Eventually.of_forall hbw)
  let G := backward μ p P B hB hp hn hlaw u f hf C hb L
  have hmeas : Measurable (fun ω ↦ w ω * G (B T ω)) := hwm.mul (G.continuous.measurable.comp (hB T))
  have hR : Integrable (fun ω ↦ w ω * G (B T ω)) (P x) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable (D * ‖G‖)
    exact Eventually.of_forall (fun ω ↦ by
      rw [norm_mul]
      exact mul_le_mul (hbw ω) (G.norm_coe_le_norm _) (norm_nonneg _) hD)
  have he : (fun ω ↦ w ω * G (B T ω)) =ᵐ[P x]
      (fun ω ↦ w ω * (∫ η, sample B u f L 0 η ∂P (B T ω))) :=
    Eventually.of_forall (fun ω ↦ congrArg (fun v ↦ w ω * v)
      (backward_eq_expectation μ p P B hB hp hn hlaw u f hf C hb ℱ hadapt hsmp hC L (B T ω)))
  exact ⟨hL, hR.congr he, (integral_product μ p P B hB hp hn hlaw u f hf C hb
    ℱ hadapt hsmp hC L x T w hw D hD hbw).trans (integral_congr_ae he)⟩

end BCCK.HeatBorelTerminal
