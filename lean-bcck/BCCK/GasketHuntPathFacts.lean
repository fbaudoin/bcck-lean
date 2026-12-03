module
public import BCCK.GasketCanonicalUsualMarkov

/-! # Normality and pathwise continuity of the original conservative process -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHuntPathFacts
open GasketDilationSpace GasketMeasurablePathKernel GasketCanonicalStrongMarkov
open GasketTransition GasketTransitionLawIntegration GasketCanonicalUsualMarkov

local notation "Ω" => C(ℝ≥0,Space)
local notation "Ωc" => fun x : Space ↦ NullMeasurableSpace Ω (law x)
local notation "forget" => PAM.ProbabilityCompletion.forget

theorem starts_at (x : Space) :
    ∀ᵐ a ∂law x, state 0 a = x := by
  rw [ae_iff]
  have h := Measure.map_apply (μ := law x) (measurable_state 0) ((measurableSet_singleton x).compl)
  rw [show (law x).map (state 0) = transition 0 x from row_marginal x 0,
    transition_zero,Kernel.id_apply] at h
  change law x (state 0 ⁻¹' ({x} : Set Space)ᶜ) = 0
  rw [← h]
  simp [Measure.dirac_apply' _ ((measurableSet_singleton x).compl)]

/-- Right and left limits at every finite time hold on every continuous path. In
particular this applies pathwise to an increasing sequence of stopping times. -/
theorem at_convergent_times (x : Space) (a : Ωc x) (u : ℕ → ℝ≥0) (t : ℝ≥0)
    (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n ↦ state (u n) (forget (law x) a)) atTop
      (𝓝 (state t (forget (law x) a))) :=
  (state_continuous (forget (law x) a)).continuousAt.tendsto.comp hu

end BCCK.GasketHuntPathFacts
