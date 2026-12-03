module

public import BCCK.L2SetProjection
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Finite-measure projected bounded-continuous tests in original L²

Actual bounded continuous functions restricted to a measurable finite-measure set
approximate every projected original L² vector. Only the restricted measure is
finite; its metric weak regularity supplies the approximation, without ambient
finite mass, local compactness or a supplied density premise.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.L2ProjectedTests
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (hμS : μ S ≠ ∞)

include hS hμS in
theorem memLp_indicator (g : X →ᵇ ℝ) : MemLp (S.indicator (g : X → ℝ)) 2 μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμS
  apply (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr
  exact MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (Eventually.of_forall g.norm_coe_le_norm)

def test (g : X →ᵇ ℝ) : Lp ℝ 2 μ :=
  (memLp_indicator μ S hS hμS g).toLp (S.indicator (g : X → ℝ))

theorem test_ae (g : X →ᵇ ℝ) :
    (test μ S hS hμS g : X → ℝ) =ᵐ[μ] S.indicator (g : X → ℝ) :=
  (memLp_indicator μ S hS hμS g).coeFn_toLp

theorem projection_test (g : X →ᵇ ℝ) :
    L2SetProjection.operator μ S hS (test μ S hS hμS g) = test μ S hS hμS g := by
  apply Lp.ext
  filter_upwards [L2SetProjection.operator_ae μ S hS (test μ S hS hμS g),
    test_ae μ S hS hμS g] with x hx hy
  rw [hx, hy]
  by_cases hxS : x ∈ S <;>
    simp only [Set.indicator_apply, hxS, ite_true, ite_false, hy]

theorem exists_test_edist_le (u : Lp ℝ 2 μ) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ g : X →ᵇ ℝ,
      edist (L2SetProjection.operator μ S hS u) (test μ S hS hμS g) ≤ ε := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμS
  have hu : MemLp (u : X → ℝ) 2 (μ.restrict S) :=
    MemLp.mono_measure Measure.restrict_le_self (Lp.memLp u)
  obtain ⟨g, hg, _⟩ := hu.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) hε
  refine ⟨g, ?_⟩
  calc
    _ = eLpNorm (S.indicator (fun x ↦ u x - g x)) 2 μ := by
      rw [Lp.edist_def]
      apply eLpNorm_congr_ae
      filter_upwards [L2SetProjection.operator_ae μ S hS u, test_ae μ S hS hμS g] with x hx hy
      change (L2SetProjection.operator μ S hS u : X → ℝ) x - test μ S hS hμS g x = _
      rw [hx, hy]
      by_cases hxS : x ∈ S <;>
        simp only [Set.indicator_apply, hxS, ite_true, ite_false, sub_self]
    _ = eLpNorm ((u : X → ℝ) - (g : X → ℝ)) 2 (μ.restrict S) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet
    _ ≤ ε := hg

theorem exists_test_norm_sub_lt (u : Lp ℝ 2 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : X →ᵇ ℝ,
      ‖L2SetProjection.operator μ S hS u - test μ S hS hμS g‖ < ε := by
  obtain ⟨g, hg⟩ := exists_test_edist_le μ S hS hμS u (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  have he : ‖L2SetProjection.operator μ S hS u - test μ S hS hμS g‖ ≤ ε / 2 := by
    simpa only [edist_dist, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (show 0 ≤ ε / 2 by positivity), dist_eq_norm] using hh
  exact ⟨g, he.trans_lt (by linarith)⟩

end BCCK.L2ProjectedTests
