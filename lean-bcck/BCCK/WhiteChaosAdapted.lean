module
public import BCCK.WhitePredictableSupport
public import BCCK.WhiteChaosJointField
/-! # The actual jointly measurable original white heat-chaos field is adapted

Genuine terminal support of the actual original heat-row lifts gives original
past measurability of every chaos term. Closedness of the actual past L² class
passes this to the convergent original chaos sum. The original null-complete
filtration then makes the SAME chosen joint field adapted, at every time and
point, including the supplied initial representative at time zero.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal TensorProduct NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteChaosAdapted
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
local notation "T" => WhiteNoiseSpace.Space μ
local notation "v₀" => HeatInitialProfile.value μ p u₀

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "K" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "I" => HilbertWienerTransport.integral D basis

local notation "V" => WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "F" => WhiteChaosJointField.field μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Every actual original heat-chaos term is measurable in its original terminal past. -/
theorem term_past (t : ℝ) (ht : 0 < t) (x : X) (k : ℕ) :
    AEStronglyMeasurable[D.filtration t.toNNReal] (I k (K t ht x k)) P := by
  cases k with
  | zero =>
    change AEStronglyMeasurable[D.filtration t.toNNReal]
      (I 0 (PAM.OrderedWienerFull.scalarKernel T (v₀ t x))) P
    exact (aestronglyMeasurable_const (b := v₀ t x)).congr
      (HilbertWienerTransport.integral_zero_ae D basis (v₀ t x)).symm
  | succ n =>
    have hm := WhitePredictableSupport.integral_measurable μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb D basis n t ht x
    rw [WhiteHeatChronologicalRows.integral_lift_kernel] at hm
    exact hm.stronglyMeasurable.aestronglyMeasurable

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The SAME convergent original heat-chaos sum retains its original terminal past. -/
theorem value_past (t : ℝ) (ht : 0 < t) (x : X) :
    AEStronglyMeasurable[D.filtration t.toNNReal] (V t ht x) P := by
  let M := lpMeas ℝ ℝ (D.filtration t.toNNReal) 2 P
  change V t ht x ∈ M
  apply (isClosed_aestronglyMeasurable (D.filtration.le t.toNNReal)).mem_of_tendsto
    (WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis t ht x)
  apply Filter.Eventually.of_forall
  intro S
  apply M.sum_mem
  intro k hk
  exact term_past μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x k

/-- EVERY positive-time section of the chosen original joint field is original-past measurable. -/
theorem field_measurable_at (t : ℝ) (ht : 0 < t) (x : X) :
    Measurable[D.filtration t.toNNReal] (fun ω ↦ F ((t,x),ω)) :=
  PredictableIntegralSupport.measurable_of_aestronglyMeasurable D t.toNNReal _
    ((value_past μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x).congr
      (WhiteChaosJointField.field_ae μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis t ht x).symm)

/-- The original joint chaos field is strongly adapted, including its true time-zero value. -/
theorem stronglyAdapted_field (x : X) :
    StronglyAdapted D.filtration (fun t : ℝ≥0 ↦ fun ω ↦ F (((t : ℝ),x),ω)) := by
  intro t
  by_cases ht : 0 < t
  · have hm := (field_measurable_at μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
        (t : ℝ) (by exact_mod_cast ht) x).stronglyMeasurable
    rw [Real.toNNReal_coe] at hm
    exact hm
  · have he : t = 0 := le_antisymm (le_of_not_gt ht) (show (0 : ℝ≥0) ≤ t from bot_le)
    subst t
    simpa only [NNReal.coe_zero, WhiteChaosJointField.field_zero] using
      (stronglyMeasurable_const : StronglyMeasurable[D.filtration 0] (fun _ : Ω ↦ u₀ x))

/-- The SAME original joint field is adapted in the original completed natural filtration. -/
theorem adapted_field (x : X) :
    Adapted D.filtration (fun t : ℝ≥0 ↦ fun ω ↦ F (((t : ℝ),x),ω)) :=
  (stronglyAdapted_field μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis x).adapted

/-- The SAME original nonnegative-time field has genuine joint measurability. -/
theorem measurable_nnField : Measurable
    (fun q : (ℝ≥0 × X) × Ω ↦ F (((q.1.1 : ℝ),q.1.2),q.2)) :=
  (WhiteChaosJointField.measurable_field μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis).comp (by fun_prop)

end BCCK.WhiteChaosAdapted
