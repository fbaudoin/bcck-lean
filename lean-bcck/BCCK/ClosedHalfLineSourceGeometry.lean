module
public import BCCK.ClosedHalfLineLebesgue
public import Mathlib.Topology.UnitInterval

/-! # The actual unbounded closed half-line is complete, proper and geodesic -/

@[expose] public section
open Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineSourceGeometry

open NestedIntervalReflectedLaw
local notation "X" => HalfLine

theorem complete_proper : CompleteSpace X ∧ ProperSpace X :=
  ⟨isClosed_Ici.completeSpace_coe,ProperSpace.of_isClosed isClosed_Ici⟩

theorem unbounded : ¬ Bornology.IsBounded (univ : Set X) := by
  intro h
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (⟨0,le_rfl⟩ : X)).mp h
  let z : X := ⟨max r 0+1, by change 0 ≤ max r 0 + 1; positivity⟩
  have hz := hr (mem_univ z)
  change dist (max r 0+1) (0:ℝ) ≤ r at hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hz
  linarith [le_max_left r (0:ℝ)]

private def segment (x y : X) (s : unitInterval) : X :=
  ⟨(1-(s:ℝ))*(x:ℝ)+(s:ℝ)*(y:ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) x.property)
      (mul_nonneg s.property.1 y.property)⟩

theorem geodesic (x y : X) :
    ∃ f : unitInterval → X, Continuous f ∧ f 0 = x ∧ f 1 = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t := by
  refine ⟨segment x y,?_ ,?_ ,?_ ,?_⟩
  · apply Continuous.subtype_mk
    fun_prop
  · exact Subtype.ext (by change (1-((0:unitInterval):ℝ))*(x:ℝ)+((0:unitInterval):ℝ)*(y:ℝ) = x; simp)
  · exact Subtype.ext (by change (1-((1:unitInterval):ℝ))*(x:ℝ)+((1:unitInterval):ℝ)*(y:ℝ) = y; simp)
  · intro s t
    change dist ((1-(s:ℝ))*(x:ℝ)+(s:ℝ)*(y:ℝ))
      ((1-(t:ℝ))*(x:ℝ)+(t:ℝ)*(y:ℝ)) = dist (x:ℝ) (y:ℝ) * dist (s:ℝ) (t:ℝ)
    rw [Real.dist_eq,Real.dist_eq,Real.dist_eq]
    have h : (1-(s:ℝ))*(x:ℝ)+(s:ℝ)*(y:ℝ)-((1-(t:ℝ))*(x:ℝ)+(t:ℝ)*(y:ℝ)) =
        ((s:ℝ)-(t:ℝ))*((y:ℝ)-(x:ℝ)) := by ring
    rw [h,abs_mul,abs_sub_comm (y:ℝ) (x:ℝ),mul_comm]

end BCCK.ClosedHalfLineSourceGeometry
