module
public import BCCK.EuclideanGaussianSource
public import BCCK.EuclideanGaussianMoment
public import BCCK.DyadicPathMarginals
public import BCCK.DyadicPathMeasurable

/-! # Continuous Euclidean paths with the actual Gaussian transition laws -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianPath

open EuclideanGaussianHeat EuclideanGaussianSource DyadicGridLaw DyadicPathLaw

variable (n : ℕ)

local notation "Xₙ" => Space n
local notation "μ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n

/-- The normalized Gaussian rows, with the exact Dirac row at time zero. -/
def transition : ℝ≥0 → Kernel Xₙ Xₙ :=
  HeatProbabilityTransition.transition μ p (properties n)

instance (t : ℝ≥0) : IsMarkovKernel (transition n t) := by
  unfold transition
  infer_instance

theorem transition_zero : transition n 0 = Kernel.id :=
  HeatProbabilityTransition.transition_zero μ p (properties n)

theorem compose (s t : ℝ≥0) : transition n t ∘ₖ transition n s = transition n (s+t) :=
  HeatProbabilityTransition.compose μ p (properties n) s t

theorem transition_pos (t : ℝ≥0) (ht : 0 < t) (x : Xₙ) :
    transition n t x = EuclideanGaussianHeat.transition t x := by
  rw [transition, HeatProbabilityTransition.transition_pos μ p (properties n) t ht x]
  congr 1
  funext y
  simp only [HeatProbabilityTransition.density, sourceKernel,
    PositiveTimeHeat.zeroExtend_of_pos _ (NNReal.coe_pos.mpr ht)]

theorem continuous_kernel :
    ContinuousOn (fun q : ℝ × (Xₙ × Xₙ) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  apply (continuousOn_kernel n).congr
  intro q hq
  exact PositiveTimeHeat.zeroExtend_of_pos _ hq q.2.1 q.2.2

/-- Paths realize the Gaussian transition at every time and carry each entire Markov grid. -/
theorem exists_path (x : Xₙ) :
    ∃ P : ProbabilityMeasure C(ℝ≥0, Xₙ),
      (∀ t : ℝ≥0, (P.map (fun a : C(ℝ≥0, Xₙ) ↦ a t) : Measure Xₙ) = transition n t x) ∧
      ∀ m, ((P : Measure C(ℝ≥0, Xₙ)).map
        (fun a : C(ℝ≥0, Xₙ) ↦ fun j ↦ a (clock m j))) = gridLaw (transition n) x m := by
  obtain ⟨C,hC⟩ := row_fourth n
  have hm : ∀ m (y : Xₙ), (∫⁻ z, edist y z^(4:ℝ) ∂transition n (mesh m) y) ≤
      (C : ℝ≥0∞)*(mesh m : ℝ≥0∞)^(2:ℝ) := by
    intro m y
    rw [transition_pos n _ (mesh_pos m)]
    exact hC (mesh m) (mesh_pos m) y
  apply DyadicPathMarginals.exists_full_pathLaw_of_rows (transition n) (transition_zero n)
    (compose n) x (by norm_num : (0 : ℝ) < 4) (by norm_num : (1 : ℝ) < 2) C hm
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (HeatTransitionContinuity.continuous_probabilities μ p (properties n)
    (continuous_kernel n)).comp (continuous_id.prodMk continuous_const)

/-- The continuous Euclidean coordinate law from each original point. -/
def pathLaw (x : Xₙ) : ProbabilityMeasure C(ℝ≥0, Xₙ) := (exists_path n x).choose

theorem evaluation_marginal (x : Xₙ) (t : ℝ≥0) :
    ((pathLaw n x).map (fun a : C(ℝ≥0, Xₙ) ↦ a t) : Measure Xₙ) = transition n t x :=
  (exists_path n x).choose_spec.1 t

theorem grid_marginal (x : Xₙ) (m : ℕ) :
    ((pathLaw n x : Measure C(ℝ≥0, Xₙ)).map (fun a : C(ℝ≥0, Xₙ) ↦ fun j ↦ a (clock m j))) =
      gridLaw (transition n) x m := (exists_path n x).choose_spec.2 m

set_option maxHeartbeats 4500000 in
theorem measurable_pathLaw : Measurable (fun x : Xₙ ↦ (pathLaw n x : Measure C(ℝ≥0, Xₙ))) := by
  let (x : Xₙ) : IsProbabilityMeasure (pathLaw n x : Measure C(ℝ≥0, Xₙ)) := (pathLaw n x).property
  apply DyadicPathMeasurable.measurable_of_grids
  intro m
  have he (x : Xₙ) : (pathLaw n x : Measure C(ℝ≥0,Xₙ)).map (DyadicPathMeasurable.grid m) =
      gridLaw (transition n) x m := grid_marginal n x m
  simp only [he]
  exact (Kernel.traj (X := fun _ ↦ Xₙ) (DiscreteMarkovGrid.step (transition n (mesh m))) 0).measurable
    |>.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)

/-- The same continuous Gaussian path laws constitute a measurable kernel from the start. -/
def law : Kernel Xₙ C(ℝ≥0, Xₙ) :=
  ⟨fun x ↦ pathLaw n x, measurable_pathLaw n⟩

instance : IsMarkovKernel (law n) where
  isProbabilityMeasure x := (pathLaw n x).property

end BCCK.EuclideanGaussianPath
