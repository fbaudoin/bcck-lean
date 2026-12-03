module

public import BCCK.SourceHeatPathLaw

/-! # The constructed continuous laws have the original strong Markov transitions -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHeatStrongMarkov

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] [CompleteSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t^(-r) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

local notation "T" => HeatProbabilityTransition.transition μ p k
local notation "Ω" => C(ℝ≥0, X)
local notation "P" => SourceHeatPathLaw.law μ p k hp r dw c C hdw hc hC hl hu

/-- The coordinate process on the actual continuous path carrier. -/
def state (t : ℝ≥0) (a : Ω) : X := a t

omit [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] [CompleteSpace X] in
theorem measurable_state (t : ℝ≥0) : Measurable (state (X := X) t) :=
  ContinuousMap.measurable_eval t

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
  [Nonempty X] [CompleteSpace X] in
theorem state_continuous (a : Ω) : Continuous (fun t ↦ state t a) :=
  a.continuous

omit [StandardBorelSpace X] [Nonempty X] [CompleteSpace X] in
theorem adapted_state : Adapted (DyadicPathPast.natural (X := X)) (state (X := X)) := by
  intro t A hA
  change MeasurableSet[DyadicPathPast.natural (X := X) t] (state t ⁻¹' A)
  rw [DyadicPathPast.natural, Filtration.natural_eq_comap]
  exact ⟨(fun b : Set.Iic t → X ↦ b ⟨t, le_rfl⟩) ⁻¹' A, measurable_pi_apply _ hA, rfl⟩

theorem row_marginal (x : X) (t : ℝ≥0) : (P x).map (state t) = T t x :=
  SourceHeatPathLaw.evaluation_marginal μ p k hp r dw c C hdw hc hC hl hu x t

theorem starts_at (x : X) : ∀ᵐ a ∂P x, state 0 a = x := by
  rw [ae_iff]
  have h := Measure.map_apply (μ := P x) (measurable_state 0) ((measurableSet_singleton x).compl)
  rw [row_marginal μ p k hp r dw c C hdw hc hC hl hu x 0,
    HeatProbabilityTransition.transition_zero μ p k, Kernel.id_apply] at h
  change P x (state 0 ⁻¹' ({x} : Set X)ᶜ) = 0
  rw [← h]
  simp [Measure.dirac_apply' _ ((measurableSet_singleton x).compl)]

/-- At all finite stopping times the constructed law has the actual original
conditional transitions. -/
theorem strongMarkov :
    StrongMarkovStateProperty.FiniteStoppingState P DyadicPathPast.natural state := by
  apply DyadicPathStrongMarkov.finiteStoppingState P T
    (HeatProbabilityTransition.transition_zero μ p k) (HeatProbabilityTransition.compose μ p k)
  · exact SourceHeatPathLaw.grid_marginal μ p k hp r dw c C hdw hc hC hl hu
  · intro g
    exact HeatTransitionContinuity.continuous_lintegral μ p k hp
      _ (ENNReal.continuous_coe.comp g.continuous) (nndist g 0 : ℝ≥0∞) ENNReal.coe_ne_top
      (fun y ↦ ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound g y))
  · exact row_marginal μ p k hp r dw c C hdw hc hC hl hu

theorem density (t : ℝ≥0) (ht : 0 < t) (x : X) (A : Set X) (hA : MeasurableSet A) :
    (P x).real (state t ⁻¹' A) = ∫ y in A, p t x y ∂μ := by
  have hh := Measure.map_apply (μ := P x) (measurable_state t) hA
  rw [row_marginal μ p k hp r dw c C hdw hc hC hl hu x t,
    HeatProbabilityTransition.transition_pos μ p k t ht x] at hh
  rw [Measure.real, ← hh, withDensity_apply _ hA]
  change (∫⁻ y in A, ENNReal.ofReal (p t x y) ∂μ).toReal = _
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hi := HeatTailDilation.row_integrable p μ k.mass t ht' x
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ (k.nonneg t ht' x)),
    ENNReal.toReal_ofReal (integral_nonneg (k.nonneg t ht' x))]

/-- The exact source transition data are obtained from the original heat kernel. -/
def transitionData : SourceHeatKernelProperties.TransitionData μ p Ω where
  law := P
  probability := fun x ↦ inferInstanceAs (IsProbabilityMeasure (P x))
  path := state
  measurable_path := measurable_state
  filtration := DyadicPathPast.natural
  density := density μ p k hp r dw c C hdw hc hC hl hu
  strong := StrongMarkovStateProperty.finiteStoppingDensity_of_state μ P DyadicPathPast.natural
    state measurable_state (fun t ↦ p t) (density μ p k hp r dw c C hdw hc hC hl hu)
    (strongMarkov μ p k hp r dw c C hdw hc hC hl hu)

end BCCK.SourceHeatStrongMarkov
