module

public import BCCK.SourceHeatTransitionMoments
public import BCCK.HeatTransitionContinuity
public import BCCK.DyadicPathMarginals
public import BCCK.DyadicPathMeasurable
public import BCCK.DyadicPathStrongMarkov

/-! # Continuous all-start laws of the original heat kernel -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHeatPathLaw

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
local notation "clock" => DyadicGridLaw.clock

include hp hdw hc hC hl hu in
/-- The constructed original starting law has all heat marginals and all
dyadic Markov grids, with continuity built into the sample space. -/
theorem exists_path (x : X) :
    ∃ P : ProbabilityMeasure Ω,
      (∀ t : ℝ≥0, (P.map (fun a : Ω ↦ a t) : Measure X) = T t x) ∧
      ∀ n, ((P : Measure Ω).map (fun a : Ω ↦ fun j ↦ a (clock n j))) =
        DyadicGridLaw.gridLaw T x n := by
  obtain ⟨L, hL⟩ := SourceHeatTransitionMoments.row_second_scale μ p k r dw c C hdw hc hC hl hu
  refine DyadicPathMarginals.exists_full_pathLaw_of_rows T
    (HeatProbabilityTransition.transition_zero μ p k) (HeatProbabilityTransition.compose μ p k)
    x (by linarith : 0 < 2 * dw) (by norm_num : (1 : ℝ) < 2) L
    (fun n y ↦ hL (DyadicGridLaw.mesh n) (DyadicGridLaw.mesh_pos n) y) ?_
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (HeatTransitionContinuity.continuous_probabilities μ p k hp).comp
    (continuous_id.prodMk continuous_const)

def pathLaw (x : X) : ProbabilityMeasure Ω :=
  (exists_path μ p k hp r dw c C hdw hc hC hl hu x).choose

local notation "P" => pathLaw μ p k hp r dw c C hdw hc hC hl hu

theorem evaluation_marginal (x : X) (t : ℝ≥0) :
    ((P x).map (fun a : Ω ↦ a t) : Measure X) = T t x :=
  (exists_path μ p k hp r dw c C hdw hc hC hl hu x).choose_spec.1 t

theorem grid_marginal (x : X) (n : ℕ) :
    ((P x : Measure Ω).map (fun a : Ω ↦ fun j ↦ a (clock n j))) =
      DyadicGridLaw.gridLaw T x n :=
  (exists_path μ p k hp r dw c C hdw hc hC hl hu x).choose_spec.2 n

theorem measurable_pathLaw : Measurable (fun x ↦ (P x : Measure Ω)) := by
  let (x : X) : IsProbabilityMeasure (P x : Measure Ω) := (P x).property
  apply DyadicPathMeasurable.measurable_of_grids
  intro n
  have he (x : X) : (P x : Measure Ω).map (DyadicPathMeasurable.grid n) =
      DyadicGridLaw.gridLaw T x n := grid_marginal μ p k hp r dw c C hdw hc hC hl hu x n
  simp only [he]
  exact (Kernel.traj (X := fun _ ↦ X)
    (DiscreteMarkovGrid.step (T (DyadicGridLaw.mesh n))) 0).measurable
    |>.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)

def law : Kernel X Ω := ⟨fun x ↦ P x, measurable_pathLaw μ p k hp r dw c C hdw hc hC hl hu⟩

instance : IsMarkovKernel (law μ p k hp r dw c C hdw hc hC hl hu) where
  isProbabilityMeasure x := (P x).property

end BCCK.SourceHeatPathLaw
