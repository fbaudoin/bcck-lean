module

public import BCCK.AhlforsSeparability
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.Compact

/-! # Properness from completeness and the actual two Ahlfors bounds

Uniformly separated sets in a bounded ball have disjoint small balls with
one common positive lower volume. Their union has finite volume, so the
separated set is finite. Maximal separated sets give finite nets. Completeness
then makes every closed ball compact. No geodesic or already-proper premise is
needed for this source consequence.
-/

@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

namespace BCCK.AhlforsProper

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (dh c C : ℝ) (hc : 0 < c)
  (hlower : ∀ x : X, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (c * r ^ dh) ≤ μ (ball x r))
  (hupper : ∀ x : X, ∀ r : ℝ, 0 < r →
    μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh))

include hc hlower hupper
/-- Every uniformly separated subset of an original bounded ball is finite. -/
theorem finite_separated (o : X) (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε)
    (s : Set X) (hs : s ⊆ closedBall o R)
    (hsep : s.Pairwise (fun x y ↦ ε < dist x y)) : s.Finite := by
  have hdis : Pairwise (fun i j : s ↦ Disjoint (ball (i : X) (ε / 2))
      (ball (j : X) (ε / 2))) := by
    intro i j hij
    apply ball_disjoint_ball
    have hd := hsep i.property j.property (Subtype.coe_ne_coe.mpr hij)
    linarith
  have hsub : (⋃ i : s, ball (i : X) (ε / 2)) ⊆ ball o (R + ε / 2 + 1) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hd := (dist_triangle z (i : X) o).trans_lt
      (add_lt_add_of_lt_of_le hi (hs i.property))
    change dist z o < R + ε / 2 + 1
    linarith
  have huf : μ (⋃ i : s, ball (i : X) (ε / 2)) ≠ ∞ :=
    ne_top_of_le_ne_top
      (AhlforsMeasure.measure_ball_lt_top dh C hupper o (R + ε / 2 + 1) (by linarith)).ne
      (measure_mono hsub)
  have hpos : 0 < ENNReal.ofReal (c * (ε / 2) ^ dh) :=
    ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _))
  have hf := Measure.finite_const_le_meas_of_disjoint_iUnion μ hpos
    (fun i : s ↦ isOpen_ball.measurableSet) hdis huf
  have he : {i : s | ENNReal.ofReal (c * (ε / 2) ^ dh) ≤ μ (ball (i : X) (ε / 2))} = univ :=
    eq_univ_of_forall (fun i ↦ hlower i (ε / 2) (by linarith))
  rw [he] at hf
  exact finite_coe_iff.mp (finite_univ_iff.mp hf)

/-- Actual closed balls have finite nets at every positive radius. -/
theorem totallyBounded_closedBall (o : X) (R : ℝ) (hR : 0 ≤ R) :
    TotallyBounded (closedBall o R) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨s, hs⟩ := zorn_subset
    {s : Set X | s ⊆ closedBall o R ∧ s.Pairwise (fun x y ↦ ε / 2 < dist x y)}
    (fun a ha hchain ↦ by
      refine ⟨⋃₀ a, ⟨?_, ?_⟩, fun t ht ↦ subset_sUnion_of_mem ht⟩
      · intro x hx
        obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp hx
        exact (ha ht).1 hxt
      · intro x hx y hy hxy
        obtain ⟨a₁, ha₁, hxa⟩ := mem_sUnion.mp hx
        obtain ⟨a₂, ha₂, hya⟩ := mem_sUnion.mp hy
        rcases hchain.total ha₁ ha₂ with h | h
        · exact (ha ha₂).2 (h hxa) hya hxy
        · exact (ha ha₁).2 hxa (h hya) hxy)
  refine ⟨s, finite_separated μ dh c C hc hlower hupper o R hR (ε / 2)
    (by linarith) s hs.1.1 hs.1.2, ?_⟩
  intro x hx
  have hn : ∃ y ∈ s, dist x y < ε := by
    by_contra! hn
    have hins : (insert x s).Pairwise (fun a b ↦ ε / 2 < dist a b) := by
      apply hs.1.2.insert
      intro y hy _
      have hd := hn y hy
      exact ⟨by linarith, by rw [dist_comm]; linarith⟩
    have hsub : insert x s ⊆ closedBall o R := insert_subset hx hs.1.1
    have hxs : x ∈ s := hs.2 ⟨hsub, hins⟩ (subset_insert x s) (mem_insert x s)
    have hd := hn x hxs
    simp only [dist_self] at hd
    linarith
  obtain ⟨y, hy, hxy⟩ := hn
  exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, hxy⟩⟩

/-- Completeness and the two original Ahlfors bounds make every closed ball compact. -/
theorem properSpace [CompleteSpace X] : ProperSpace X := by
  constructor
  intro o R
  by_cases hR : 0 ≤ R
  · exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨totallyBounded_closedBall μ dh c C hc hlower hupper o R hR,
        isClosed_closedBall.isComplete⟩
  · rw [closedBall_eq_empty.mpr (lt_of_not_ge hR)]
    exact isCompact_empty

/-- Every original open ball has compact closure, as used in the source killed-kernel argument. -/
theorem isCompact_closure_ball [CompleteSpace X] (x : X) (r : ℝ) :
    IsCompact (closure (ball x r)) := by
  have : ProperSpace X := properSpace μ dh c C hc hlower hupper
  exact Metric.isCompact_closure_ball

end BCCK.AhlforsProper
