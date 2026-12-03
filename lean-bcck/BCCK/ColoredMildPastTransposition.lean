module
public import BCCK.ColoredMildCompetitor

/-! # Conditional transposition of the original signed mild relation -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredMildPastTransposition

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (γ : ℝ) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p hp) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
  (u₀ : X → ℝ) (β : ℝ)
  (s : ColoredMildCompetitor.Solution μ p hp γ D basis u₀ β)

local notation "kernelMeasurable" => RieszKernel.measurable γ p hp
local notation "term" => ColoredMildCompetitor.term μ p hp γ D s.toField
local notation "mean" => HeatInitialProfile.value μ p u₀

/-- Keeping the terminal heat row fixed, read the actual stochastic integral
at an intermediate time on the original sample space. -/
def pastProcess (T : ℝ≥0) (x : X) (a : ℝ≥0) : Ω → ℝ :=
  let e := term T x
  GivenScalarIntegral.process μ kernelMeasurable D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field a

/-- At a deterministic cutoff, the actual conditional mean is the frozen
original mild integral run only to that cutoff. -/
theorem condExp_eq_pastProcess (T : ℝ≥0) (x : X) (a : ℝ≥0) (ha : a ≤ T) :
    P[fun ω ↦ s.value ((T,x),ω) | D.filtration a] =ᵐ[P]
      (fun ω ↦ mean T x + β * pastProcess μ p hp γ D basis u₀ β s T x a ω) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let e := term T x
  let M := pastProcess μ p hp γ D basis u₀ β s T x
  have hm : Martingale M D.filtration P :=
    GivenScalarIntegral.martingale_process μ kernelMeasurable D basis e.horizon e.field
      e.membership e.measurable_field e.admissible_field e.adapted_field
  have hF : Set.EqOn (fun ω ↦ mean T x + β * ColoredScalarTerms.value basis e ω)
      ((fun _ ↦ mean T x) + β • M T) Set.univ := by
    intro ω _
    rfl
  have hEq : (fun ω ↦ s.value ((T,x),ω)) =ᵐ[P] (fun _ ↦ mean T x) + β • M T :=
    (s.mild T x).trans (Filter.EventuallyEq.of_eq (funext fun ω ↦ hF (Set.mem_univ ω)))
  calc
    _ =ᵐ[P] P[(fun _ ↦ mean T x) + β • M T | D.filtration a] := condExp_congr_ae hEq
    _ =ᵐ[P] P[(fun _ ↦ mean T x) | D.filtration a] + P[β • M T | D.filtration a] :=
      condExp_add (integrable_const _) ((hm.integrable T).smul β) _
    _ =ᵐ[P] (fun _ ↦ mean T x) + β • P[M T | D.filtration a] := by
      rw [condExp_const (D.filtration.le a)]
      exact Filter.EventuallyEq.rfl.add (condExp_smul β _ _)
    _ =ᵐ[P] _ := Filter.EventuallyEq.rfl.add ((hm.condExp_ae_eq ha).const_smul β)

/-- The conditional restriction has a continuous version in the cutoff
parameter, for each original terminal time and point. -/
theorem continuous_pastMean (T : ℝ≥0) (x : X) (ω : Ω) :
    Continuous (fun a ↦ mean T x + β * pastProcess μ p hp γ D basis u₀ β s T x a ω) := by
  let e := term T x
  exact continuous_const.add (continuous_const.mul
    (GivenScalarIntegral.continuous_process μ kernelMeasurable D basis e.horizon e.field
      e.membership e.measurable_field e.admissible_field e.adapted_field ω))

end BCCK.ColoredMildPastTransposition
