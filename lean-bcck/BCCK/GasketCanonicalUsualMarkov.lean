module
public import BCCK.GasketCanonicalStrongMarkov
public import BCCK.UsualStrongMarkovConditional

/-! # Strong Markov at finite stops under the original gasket laws with usual augmentation -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalUsualMarkov
open GasketDilationSpace GasketMeasurablePathKernel GasketCanonicalStrongMarkov
open GasketTransition GasketTransitionLawIntegration

local notation "Ω" => C(ℝ≥0,Space)

theorem adapted_state : Adapted filtration state := by
  intro t A hA
  change MeasurableSet[DyadicPathPast.natural (X := Space) t] (state t ⁻¹' A)
  rw [DyadicPathPast.natural,Filtration.natural_eq_comap]
  exact ⟨(fun b : Set.Iic t → Space ↦ b ⟨t,le_rfl⟩) ⁻¹' A,measurable_pi_apply _ hA,rfl⟩

theorem integral_state (u : ℝ≥0) (x : Space) (g : Space → ℝ) (hg : Measurable g) :
    (∫ a, g (state u a) ∂law x) = ∫ y, g y ∂transition u x := by
  rw [← row_marginal x u]
  exact (integral_map (measurable_state u).aemeasurable hg.aestronglyMeasurable).symm

theorem continuous_state_average (u : ℝ≥0) (hu : 0 < u)
    (g : BoundedContinuousFunction Space ℝ) :
    Continuous (fun x ↦ ∫ a, g (state u a) ∂law x) := by
  simp_rw [integral_state u _ g g.continuous.measurable]
  exact (GasketTransitionContinuity.continuous_average g g.continuous.measurable ‖g‖
    g.norm_coe_le_norm).comp (continuous_const.prodMk continuous_id :
      Continuous (fun x : Space ↦ ((⟨u,hu⟩ : Ioi (0 : ℝ≥0)),x)))

/-- Usual filtration for the literal continuous path law started at (x). -/
abbrev usual (x : Space) :=
  UsualStrongMarkovLimit.usual (law x) filtration

local notation "Ωc" => fun x : Space ↦ NullMeasurableSpace Ω (law x)
local notation "forget" => PAM.ProbabilityCompletion.forget

theorem strongMarkov_usual (x : Space) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (usual x)
      (fun a : Ωc x ↦ (τ (forget (law x) a) : WithTop ℝ≥0)))
    (u : ℝ≥0) (hu : 0 < u) (f : Space → ℝ) (hf : Measurable f)
    (C : ℝ) (hb : ∀ z, ‖f z‖ ≤ C) :
    Integrable (fun a : Ωc x ↦ f (state (τ (forget (law x) a)+u) (forget (law x) a)))
      (law x).completion ∧
    ((law x).completion)[(fun a : Ωc x ↦ f (state (τ (forget (law x) a)+u) (forget (law x) a))) |
      hτ.measurableSpace] =ᵐ[(law x).completion]
      (fun a : Ωc x ↦ ∫ b, f (state u b) ∂law (state (τ (forget (law x) a)) (forget (law x) a))) :=
  UsualStrongMarkovConditional.conditional law measurable_pathLaw filtration state
    adapted_state state_continuous strongMarkov x τ hτ u hu (continuous_state_average u hu) f hf C hb

end BCCK.GasketCanonicalUsualMarkov
