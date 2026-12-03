module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.UnitInterval

/-! # Actual Euclidean geometry and Lebesgue volume -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.EuclideanSourceGeometry

variable (n : ℕ)

abbrev Space := EuclideanSpace ℝ (Fin n)

/-- The Lebesgue mass coefficient is the usual volume of the Euclidean unit ball. -/
def coefficient : ℝ := (volume : Measure (Space n)).real (Metric.ball 0 1)

theorem coefficient_pos : 0 < coefficient n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- Exact mass of each positive-radius ball in the original Euclidean metric. -/
theorem volume_ball (x : Space n) (r : ℝ) (hr : 0 < r) :
    (volume : Measure (Space n)) (Metric.ball x r) =
      ENNReal.ofReal (coefficient n * r^(n:ℝ)) := by
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace, Fintype.card_fin]
  rw [Real.rpow_natCast, mul_comm (coefficient n), ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rw [coefficient, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- Finite-dimensional Euclidean space is complete and proper. -/
theorem complete_proper : CompleteSpace (Space n) ∧ ProperSpace (Space n) :=
  ⟨inferInstance, inferInstance⟩

/-- The actual Euclidean space is unbounded in every positive finite dimension. -/
theorem unbounded (hn : 0 < n) : ¬ Bornology.IsBounded (Set.univ : Set (Space n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact NormedSpace.unbounded_univ ℝ (Space n)

/-- The straight segment has the exact constant-speed Euclidean distance law. -/
theorem segment_distance (x y : Space n) (s t : ℝ) :
    dist (x + s • (y-x)) (x + t • (y-x)) = dist x y * dist s t := by
  rw [dist_eq_norm, dist_eq_norm, Real.dist_eq]
  have h : (x + s • (y-x)) - (x + t • (y-x)) = (s-t) • (y-x) := by
    rw [sub_smul]
    abel
  rw [h, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x, mul_comm, dist_eq_norm]

/-- Every two points are connected by a continuous interval path at constant speed. -/
theorem geodesic (x y : Space n) :
    ∃ f : unitInterval → Space n, Continuous f ∧ f 0 = x ∧ f 1 = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t := by
  refine ⟨fun t ↦ x + (t : ℝ) • (y-x), by fun_prop, by simp, ?_, ?_⟩
  · simp
  · intro s t
    exact segment_distance n x y s t

end BCCK.EuclideanSourceGeometry
