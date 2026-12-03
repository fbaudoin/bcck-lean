module

public import BCCK.ContinuousHilbertNoise
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # A continuous standard Brownian law from the original temporal noise -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BCCK.StandardBrownianContinuousLaw

variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space ℝ))

local notation "P" => IsonormalConstruction.law ι
local notation "U" => fun t ↦
  (ElementaryTemporalIntegral.increment basis 0 t (1 : ℝ) : IsonormalConstruction.Sample ι → ℝ)

/-- The concrete scalar temporal integral has the Brownian finite-dimensional laws. -/
theorem preBrownian_integral : IsPreBrownianReal U P := by
  have hG : IsGaussianProcess U P :=
    (IsonormalConstruction.jointly_gaussian_realization basis).comp_right
      (fun t ↦ ElementaryTemporalIntegral.interval 0 t (1:ℝ))
  apply hG.isPreBrownianReal_of_covariance
  · exact fun t ↦ ElementaryTemporalIntegral.mean_increment basis 0 t (1:ℝ)
  · intro s t hst
    rw [covariance_eq_sub (hG.hasGaussianLaw_eval s).memLp_two (hG.hasGaussianLaw_eval t).memLp_two,
      ElementaryTemporalIntegral.mean_increment, ElementaryTemporalIntegral.mean_increment,
      mul_zero, sub_zero]
    change (∫ ω, IsonormalConstruction.realization basis
      (ElementaryTemporalIntegral.interval 0 s (1:ℝ)) ω *
      IsonormalConstruction.realization basis (ElementaryTemporalIntegral.interval 0 t (1:ℝ)) ω ∂P)
        = (s : ℝ)
    rw [IsonormalConstruction.covariance_realization, ContinuousHilbertNoise.inner_initial_intervals,
      min_eq_left (show (s:ℝ) ≤ t from hst)]
    simp

/-- The checked continuous modification on the concrete Gaussian probability space
is a standard Brownian motion. -/
theorem brownian_version : IsBrownianReal (ContinuousHilbertNoise.version basis (1:ℝ)) P :=
  ⟨(preBrownian_integral basis).congr (fun t ↦ (ContinuousHilbertNoise.version_ae basis 1 t).symm),
    Filter.Eventually.of_forall (ContinuousHilbertNoise.continuous_version basis 1)⟩

/-- Read the repaired continuous trajectory as a path-space random variable. -/
def path (ω : IsonormalConstruction.Sample ι) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ ContinuousHilbertNoise.version basis (1:ℝ) t ω,
    ContinuousHilbertNoise.continuous_version basis 1 ω⟩

theorem measurable_path : Measurable (path basis) :=
  ContinuousMap.measurable_iff_eval.mpr (fun t ↦ ContinuousHilbertNoise.measurable_version basis 1 t)

/-- The actual continuous path law has standard Brownian evaluations. -/
theorem exists_law :
    ∃ ν : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun t (a : C(ℝ≥0, ℝ)) ↦ a t) (ν : Measure C(ℝ≥0, ℝ)) := by
  obtain ⟨s,_,b,_⟩ := TemporalNoise.exists_countable_noise (H := ℝ)
  let Q := IsonormalConstruction.law s
  let μ := Q.map (path b)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_path b).aemeasurable).mpr inferInstance
  refine ⟨⟨μ,inferInstance⟩, ⟨⟨fun I ↦ ?_⟩, Filter.Eventually.of_forall (fun a ↦ a.continuous)⟩⟩
  have hm : Measurable (fun a : C(ℝ≥0, ℝ) ↦ I.restrict (a : ℝ≥0 → ℝ)) :=
    Measurable.of_eval (fun i ↦ (continuous_eval_const (i : ℝ≥0)).measurable)
  refine ⟨hm.aemeasurable,?_⟩
  change μ.map (fun a : C(ℝ≥0, ℝ) ↦ I.restrict (a : ℝ≥0 → ℝ)) = _
  rw [show μ = Q.map (path b) from rfl, Measure.map_map hm (measurable_path b)]
  exact ((brownian_version b).toIsPreBrownianReal.hasLaw I).map_eq

/-- A concrete probability measure on continuous real trajectories. -/
def law : ProbabilityMeasure C(ℝ≥0, ℝ) := exists_law.choose

theorem brownian :
    IsBrownianReal (fun t (a : C(ℝ≥0, ℝ)) ↦ a t) (law : Measure C(ℝ≥0, ℝ)) :=
  exists_law.choose_spec

end BCCK.StandardBrownianContinuousLaw
