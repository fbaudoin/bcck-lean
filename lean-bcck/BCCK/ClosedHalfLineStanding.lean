module
public import BCCK.ClosedHalfLineHunt
public import BCCK.ClosedHalfLineContinuousCore
public import BCCK.ClosedHalfLineSourceGeometry

/-! # The source standing clauses on the original reflected half-line -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineStanding

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
open ClosedHalfLineLebesgue ClosedHalfLineClosedForm ClosedHalfLineHeatKernel
local notation "X" => HalfLine
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "q" => imageKernel
local notation "j" => ClosedHalfLineClosedForm.inclusion
local notation "P" => semigroup.operator

/-- The closed form realizes all three source form clauses on the same Lebesgue classes. -/
theorem form :
    SourceDirichletFormContract.Dirichlet μ j ∧ SourceDirichletFormContract.Regular μ j ∧
      SourceDirichletFormContract.StronglyLocal μ j :=
  ⟨dirichlet,regular,stronglyLocal⟩

theorem conservative (t : ℝ≥0) (x : X) : (∫ _ : X, (1:ℝ) ∂transition t x) = 1 := by
  simp

theorem generator_nonpos {f a : Lp ℝ 2 μ} (h : (f,a) ∈ semigroup.generator.graph) :
    inner ℝ f a ≤ 0 := by
  have hc := OriginalHeatContraction.norm_apply_le μ q continuousOn_kernel properties.nonneg
    properties.mass (fun t _ x y ↦ properties.symmetric t x y) (1/2) ClosedHalfLineHeatKernel.upperConstant
    upper semigroup
  exact SemigroupGeneratorGraph.inner_nonpos_of_rightDerivative P hc semigroup.zero
    ((semigroup.graph f a).mpr h)

/-- The very same reflected heat kernel precludes every source lower bound with walk dimension > 2. -/
theorem no_strict_walk_dimension (d c C : ℝ) (hd : 2 < d) (hc : 0 < c) :
    ¬ ∀ t > 0, ∀ x y : X,
      c * t ^ (-(1:ℝ)/d) * Real.exp (-(C * (dist x y ^ d / t) ^ (1 / (d-1)))) ≤ q t x y := by
  intro h
  apply endpoint_no_lower d c hd hc
  intro t ht
  let o : X := ⟨0,le_rfl⟩
  have h' := h t ht o o
  have hd' : d ≠ 0 := by linarith
  have he : (1:ℝ) / (d-1) ≠ 0 := div_ne_zero one_ne_zero (by linarith)
  simpa only [dist_self,Real.zero_rpow hd',zero_div,Real.zero_rpow he,mul_zero,neg_zero,
    Real.exp_zero,mul_one] using h'

end BCCK.ClosedHalfLineStanding
