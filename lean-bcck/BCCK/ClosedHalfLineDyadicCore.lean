module

public import BCCK.ClosedHalfLineDyadicCompatibility
public import BCCK.ClosedHalfLineContinuousCore

/-! # The dyadic energy agrees on a dense core of the actual shifted half-line form -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineDyadicCompatibility

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
open ClosedHalfLineClosedForm ClosedHalfLineEvenEnergy ClosedHalfLineEvenExtension
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure Line)
local notation "j" => ClosedHalfLineClosedForm.inclusion
local notation "J" => EuclideanGaussianClosedForm.inclusion 1

/-- Half-line form elements with scalar compact \(C^1\) even extensions. -/
def testCore : Set SpaceOfForm :=
  {u | ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
    (∀ r, f (-r) = f r) ∧ (j u : HalfLine → ℝ) =ᵐ[μ] fun y ↦ f y}

theorem dense_testCore : Dense testCore := by
  apply Metric.dense_iff.mpr
  intro u ε hε
  have he : IsEven (J (extendEnergy u)) := by
    rw [inclusion_extend]
    exact (mem_range_isometry_iff _).mp ⟨j u, rfl⟩
  obtain ⟨v, g, hv, hrep, hdiff, hcomp, heven⟩ :=
    EuclideanGaussianEvenForm.exists_even_compact_smooth (extendEnergy u) he ε hε
  have hvEven : IsEven (J v) := by
    filter_upwards [hrep, EuclideanGaussianEvenForm.neg_measurePreserving.quasiMeasurePreserving.ae_eq_comp hrep]
      with x hx hx'
    exact hx'.trans ((heven x).trans hx.symm)
  obtain ⟨w, hw, hrep', _, _⟩ := preimage_core v hvEven g hrep hdiff.continuous hcomp
  let f : ℝ → ℝ := fun x ↦ Real.sqrt 2 * g (axisIso x)
  refine ⟨w, ?_, ⟨f, ?_, ?_, ?_, hrep'⟩⟩
  · change dist w u < ε
    rw [← energyIsometry.isometry.dist_eq w u]
    change dist (extendEnergy w) (extendEnergy u) < ε
    rwa [hw]
  · have hc : ContDiff ℝ 1 (g ∘ axisIso) := (hdiff.of_le (by simp)).comp
      axisIso.toContinuousLinearEquiv.contDiff
    exact ContDiff.const_smul (Real.sqrt 2) hc
  · exact (hcomp.comp_homeomorph axisIso.toHomeomorph).comp_left (mul_zero _)
  · intro x
    dsimp only [f]
    rw [map_neg axisIso, heven]

end BCCK.ClosedHalfLineDyadicCompatibility
