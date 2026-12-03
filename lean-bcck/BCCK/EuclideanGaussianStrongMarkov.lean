module
public import BCCK.EuclideanGaussianPath
public import BCCK.DyadicPathStrongMarkov

/-! # The actual Euclidean Gaussian path laws are strong Markov -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianStrongMarkov

open EuclideanGaussianHeat EuclideanGaussianSource
open EuclideanGaussianPath

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "Ω" => C(ℝ≥0, Space n)
local notation "νₙ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n

def filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
  DyadicPathPast.natural

def state (t : ℝ≥0) (a : Ω) : Xₙ := a t

theorem measurable_state (t : ℝ≥0) : Measurable (state n t) :=
  ContinuousMap.measurable_eval t

theorem state_continuous (a : Ω) : Continuous (fun t ↦ state n t a) :=
  a.continuous

theorem adapted_state : Adapted (filtration n) (state n) := by
  intro t A hA
  change MeasurableSet[DyadicPathPast.natural (X := Space n) t] (state n t ⁻¹' A)
  rw [DyadicPathPast.natural,Filtration.natural_eq_comap]
  exact ⟨(fun b : Set.Iic t → Space n ↦ b ⟨t,le_rfl⟩) ⁻¹' A,measurable_pi_apply _ hA,rfl⟩

theorem row_marginal (x : Xₙ) (t : ℝ≥0) :
    (law n x).map (state n t) = EuclideanGaussianPath.transition n t x :=
  evaluation_marginal n x t

theorem starts_at (x : Xₙ) : ∀ᵐ a ∂law n x, state n 0 a = x := by
  rw [ae_iff]
  have h := Measure.map_apply (μ := law n x) (measurable_state n 0) ((measurableSet_singleton x).compl)
  rw [row_marginal n x 0, transition_zero n, Kernel.id_apply] at h
  change law n x (state n 0 ⁻¹' ({x} : Set Xₙ)ᶜ) = 0
  rw [← h]
  simp [Measure.dirac_apply' _ ((measurableSet_singleton x).compl)]

theorem strongMarkov :
    StrongMarkovStateProperty.FiniteStoppingState (law n) (filtration n) (state n) := by
  apply DyadicPathStrongMarkov.finiteStoppingState (law n) (EuclideanGaussianPath.transition n)
    (transition_zero n) (compose n)
  · exact grid_marginal n
  · intro g
    exact HeatTransitionContinuity.continuous_lintegral νₙ p (properties n) (continuous_kernel n)
      _ (ENNReal.continuous_coe.comp g.continuous) (nndist g 0 : ℝ≥0∞) ENNReal.coe_ne_top
      (fun y ↦ ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound g y))
  · exact row_marginal n

theorem density (t : ℝ≥0) (ht : 0 < t) (x : Xₙ) (A : Set Xₙ) (hA : MeasurableSet A) :
    (law n x).real (state n t ⁻¹' A) = ∫ y in A, p t x y ∂νₙ := by
  have hh := Measure.map_apply (μ := law n x) (measurable_state n t) hA
  rw [row_marginal n x t, EuclideanGaussianPath.transition_pos n t ht x] at hh
  rw [Measure.real, ← hh]
  simpa only [Measure.real, sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ (NNReal.coe_pos.mpr ht)] using
    EuclideanGaussianHeat.transition_density t (NNReal.coe_pos.mpr ht) x A hA

/-- The defining transition data on the continuous Euclidean path space. -/
def transitionData : SourceHeatKernelProperties.TransitionData νₙ p Ω where
  law := law n
  probability := fun x ↦ inferInstanceAs (IsProbabilityMeasure (law n x))
  path := state n
  measurable_path := measurable_state n
  filtration := filtration n
  density := density n
  strong := StrongMarkovStateProperty.finiteStoppingDensity_of_state νₙ (law n) (filtration n)
    (state n) (measurable_state n) (fun t ↦ p t) (density n) (strongMarkov n)

end BCCK.EuclideanGaussianStrongMarkov
