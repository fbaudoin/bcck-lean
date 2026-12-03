module

public import BCCK.FiniteCollarHeat
public import BCCK.L2ProjectedTests
public import BCCK.HeatCylinderMarkov

/-! # Actual original backward expectations and finite collar L² products

Finite ball mass gives genuine original L² classes of the continuous collar
averages. The original transition law identifies every average with the literal
heat action. Exact classes equal the genuine alternating heat/collar products,
and inherit their reversed-list pairing. No point evaluation of L², global
finite measure, killed symmetry or canonical energy-domain premise is used.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.FiniteCollarExpectation
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
  (hpcont : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (z : X) (R : ℝ) (m : ℕ) (hball : μ (Metric.ball z R) ≠ ∞)

local notation "χ" => BallSurvivalCutoff.observable z R m

omit [SecondCountableTopology X] mΩ [SFinite μ] in
theorem collar_test_ae (g : X →ᵇ ℝ) :
    (FiniteCollarHeat.collar μ z R m
      (L2ProjectedTests.test μ (Metric.ball z R) measurableSet_ball hball g) : X → ℝ)
      =ᵐ[μ] fun x ↦ χ x * g x := by
  filter_upwards [L2BoundedMultiplier.operator_ae μ χ
    (L2ProjectedTests.test μ (Metric.ball z R) measurableSet_ball hball g),
    L2ProjectedTests.test_ae μ (Metric.ball z R) measurableSet_ball hball g] with x hx hy
  change (L2BoundedMultiplier.operator μ χ _ : X → ℝ) x = _
  rw [hx, hy]
  by_cases hxb : x ∈ Metric.ball z R
  · rw [Set.indicator_of_mem hxb]
  · rw [Set.indicator_of_notMem hxb, mul_zero]
    have hz : χ x = 0 := by
      apply BallSurvivalCutoff.eq_zero
      have hh : R ≤ dist x z := le_of_not_gt (by simpa only [Metric.mem_ball, dist_comm] using hxb)
      have hh' : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
    rw [hz, zero_mul]

include hball in
omit [SecondCountableTopology X] mΩ [SFinite μ] in
theorem memLp_collar (g : X →ᵇ ℝ) : MemLp (fun x ↦ χ x * g x) 2 μ :=
  MemLp.ae_eq (collar_test_ae μ z R m hball g)
    (Lp.memLp (FiniteCollarHeat.collar μ z R m
      (L2ProjectedTests.test μ (Metric.ball z R) measurableSet_ball hball g)))

/-- Genuine backward original-law averages; the collars at both endpoints are literal. -/
def backward (g : X →ᵇ ℝ) : List {s : ℝ≥0 // 0 < s} → (X →ᵇ ℝ)
  | [] => χ * g
  | s :: L => χ * HeatCylinderMarkov.average μ p P B hB hpcont hn hlaw s (backward g L)

include hball in
omit [SFinite μ] in
theorem memLp_backward (g : X →ᵇ ℝ) (L : List {s : ℝ≥0 // 0 < s}) :
    MemLp (backward μ p hn P B hB hpcont hlaw z R m g L : X → ℝ) 2 μ := by
  cases L with
  | nil => exact memLp_collar μ z R m hball g
  | cons s L => exact memLp_collar μ z R m hball _

/-- The original L² class of the actual finite backward expectation. -/
def backwardClass (g : X →ᵇ ℝ) (L : List {s : ℝ≥0 // 0 < s}) : Lp ℝ 2 μ :=
  (memLp_backward μ p hn P B hB hpcont hlaw z R m hball g L).toLp _

omit [SFinite μ] in
theorem backwardClass_ae (g : X →ᵇ ℝ) (L : List {s : ℝ≥0 // 0 < s}) :
    (backwardClass μ p hn P B hB hpcont hlaw z R m hball g L : X → ℝ) =ᵐ[μ]
      backward μ p hn P B hB hpcont hlaw z R m g L :=
  (memLp_backward μ p hn P B hB hpcont hlaw z R m hball g L).coeFn_toLp

include hp hn hB hlaw in
omit [SFinite μ] in
theorem average_eq_action (s : {s : ℝ≥0 // 0 < s}) (g : X →ᵇ ℝ)
    (u : Lp ℝ 2 μ) (hrep : (u : X → ℝ) =ᵐ[μ] g) (x : X) :
    HeatCylinderMarkov.average μ p P B hB hpcont hn hlaw s g x =
      HeatL2Operator.action μ (p s) u x := by
  change (∫ ω, g (B s ω) ∂P x) = _
  rw [HeatTransitionExpectation.expectation μ (P x) (B s) (hB s) (p s)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn s (NNReal.coe_pos.mpr s.2)) x
    (hlaw s s.2 x) g g.continuous.measurable]
  apply integral_congr_ae
  filter_upwards [hrep] with y hy
  rw [hy]

/-- The ACTUAL finite original-law expectation class equals the constructed heat/collar product. -/
theorem backwardClass_eq_operator (g : X →ᵇ ℝ) (L : List {s : ℝ≥0 // 0 < s}) :
    backwardClass μ p hn P B hB hpcont hlaw z R m hball g L =
      FiniteCollarHeat.operator μ p hp hn hmass hsym r C hu z R m L
        (L2ProjectedTests.test μ (Metric.ball z R) measurableSet_ball hball g) := by
  induction L with
  | nil =>
    apply Lp.ext
    exact (backwardClass_ae μ p hn P B hB hpcont hlaw z R m hball g []).trans
      (collar_test_ae μ z R m hball g).symm
  | cons s L ih =>
    let u := backwardClass μ p hn P B hB hpcont hlaw z R m hball g L
    have hu' := backwardClass_ae μ p hn P B hB hpcont hlaw z R m hball g L
    have hact := HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu
      s (NNReal.coe_pos.mpr s.2) u
    have hmul := L2BoundedMultiplier.operator_ae μ χ
      (FiniteCollarHeat.heat μ p hp hn hmass hsym r C hu s u)
    change _ = FiniteCollarHeat.collar μ z R m
      (FiniteCollarHeat.heat μ p hp hn hmass hsym r C hu s
        (FiniteCollarHeat.operator μ p hp hn hmass hsym r C hu z R m L _))
    rw [← ih]
    apply Lp.ext
    filter_upwards [backwardClass_ae μ p hn P B hB hpcont hlaw z R m hball g (s :: L),
      hact, hmul] with x hx ha hm
    change _ = (L2BoundedMultiplier.operator μ χ
      (FiniteCollarHeat.heat μ p hp hn hmass hsym r C hu s u) : X → ℝ) x
    change (FiniteCollarHeat.heat μ p hp hn hmass hsym r C hu s u : X → ℝ) x = _ at ha
    rw [hm, ha, hx]
    change χ x * HeatCylinderMarkov.average μ p P B hB hpcont hn hlaw s
      (backward μ p hn P B hB hpcont hlaw z R m g L) x = _
    rw [average_eq_action μ p hp hn P B hB hpcont hlaw s _ u hu' x]
    rfl

include hp hmass hsym hu in
/-- Actual backward expectations have the finite reversed-grid Hilbert pairing. -/
theorem inner_backwardClass_reverse (g f : X →ᵇ ℝ) (L : List {s : ℝ≥0 // 0 < s}) :
    inner ℝ (backwardClass μ p hn P B hB hpcont hlaw z R m hball g L)
      (L2ProjectedTests.test μ (Metric.ball z R) measurableSet_ball hball f) =
    inner ℝ (L2ProjectedTests.test μ (Metric.ball z R) measurableSet_ball hball g)
      (backwardClass μ p hn P B hB hpcont hlaw z R m hball f L.reverse) := by
  rw [backwardClass_eq_operator μ p hp hn hmass hsym r C hu P B hB hpcont hlaw,
    backwardClass_eq_operator μ p hp hn hmass hsym r C hu P B hB hpcont hlaw]
  exact FiniteCollarHeat.inner_operator_reverse μ p hp hn hmass hsym r C hu z R m L _ _

end BCCK.FiniteCollarExpectation
