module

public import BCCK.L2ProjectedTests
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # ProjectedL2Symmetry

The proved finite-measure projected bounded-continuous tests approximate every
ball-projected original L² vector. Two closed-set continuity arguments extend
symmetric pairings on those tests to all supported vectors. Actual absorption
by the symmetric set projection then gives all ambient L² pairings, without a
global finite-measure or energy-domain identification premise.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Topology Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.ProjectedL2Symmetry
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (hμS : μ S ≠ ∞)

local notation "Q" => L2SetProjection.operator μ S hS
local notation "V" => L2ProjectedTests.test μ S hS hμS

theorem projection_mem_closure (u : Lp ℝ 2 μ) : Q u ∈ closure (range V) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g, hg⟩ := L2ProjectedTests.exists_test_norm_sub_lt μ S hS hμS u ε hε
  exact ⟨V g, mem_range_self g, by simpa only [dist_eq_norm] using hg⟩

/-- Actual finite-measure projected continuous tests determine every supported symmetric L² pairing. -/
theorem inner_of_tests (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hleft : (Q).comp A = A) (hright : A.comp Q = A)
    (htests : ∀ g f : X →ᵇ ℝ, inner ℝ (A (V g)) (V f) = inner ℝ (V g) (A (V f)))
    (u v : Lp ℝ 2 μ) : inner ℝ (A u) v = inner ℝ u (A v) := by
  have hfirst (g : X →ᵇ ℝ) (v' : Lp ℝ 2 μ) (hv' : v' ∈ closure (range V)) :
      inner ℝ (A (V g)) v' = inner ℝ (V g) (A v') := by
    have hc : IsClosed {w : Lp ℝ 2 μ | inner ℝ (A (V g)) w = inner ℝ (V g) (A w)} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner A.continuous)
    exact (closure_minimal (by rintro _ ⟨f, rfl⟩; exact htests g f) hc) hv'
  have hsecond : inner ℝ (A (Q u)) (Q v) = inner ℝ (Q u) (A (Q v)) := by
    have hc : IsClosed {w : Lp ℝ 2 μ | inner ℝ (A w) (Q v) = inner ℝ w (A (Q v))} :=
      isClosed_eq (A.continuous.inner continuous_const) (continuous_id.inner continuous_const)
    exact (closure_minimal (by
      rintro _ ⟨g, rfl⟩
      exact hfirst g _ (projection_mem_closure μ S hS hμS v)) hc)
      (projection_mem_closure μ S hS hμS u)
  have hl (w : Lp ℝ 2 μ) : Q (A w) = A w := congrArg (fun F : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ F w) hleft
  have hr (w : Lp ℝ 2 μ) : A (Q w) = A w := congrArg (fun F : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ F w) hright
  calc
    inner ℝ (A u) v = inner ℝ (Q (A u)) v := by rw [hl]
    _ = inner ℝ (A u) (Q v) := L2SetProjection.inner_comm μ S hS _ _
    _ = inner ℝ (A (Q u)) (Q v) := by rw [hr]
    _ = inner ℝ (Q u) (A (Q v)) := hsecond
    _ = inner ℝ u (Q (A (Q v))) := L2SetProjection.inner_comm μ S hS _ _
    _ = inner ℝ u (A v) := by rw [hl, hr]

end BCCK.ProjectedL2Symmetry
