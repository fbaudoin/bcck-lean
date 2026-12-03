module

public import BCCK.AhlforsMeasure
public import Mathlib.Order.Zorn
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

/-! # Countable geometry and diagonal nullness from the actual Ahlfors bounds

Positive measure of balls and sigma-finiteness force separated sets to be
countable. Maximal separated sets then give countable nets at every scale.
The BCCK lower bound supplies positive balls, while its upper bound supplies
sigma-finiteness. Thus second countability and product-diagonal nullness are
derived from the original measure, not added to the paper's assumptions.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace BCCK.AhlforsSeparability

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- Every uniformly separated set is countable under a sigma-finite positive-ball measure. -/
theorem countable_of_separated [SFinite μ]
    (hpos : ∀ x : X, ∀ r : ℝ, 0 < r → 0 < μ (ball x r))
    (ε : ℝ) (hε : 0 < ε) (s : Set X) (hs : s.Pairwise (fun x y ↦ ε < dist x y)) :
    s.Countable := by
  have hdis : Pairwise (fun i j : s ↦ Disjoint (ball (i : X) (ε / 2)) (ball (j : X) (ε / 2))) := by
    intro i j hij
    apply ball_disjoint_ball
    have h := hs i.property j.property (Subtype.coe_ne_coe.mpr hij)
    linarith
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := μ) (fun i : s ↦ isOpen_ball.measurableSet) hdis
  have hall : {i : s | 0 < μ (ball (i : X) (ε / 2))} = univ := by
    apply eq_univ_of_forall
    intro i
    exact hpos i (ε / 2) (by linarith)
  rw [hall] at hc
  exact countable_coe_iff.mp (countable_univ_iff.mp hc)

/-- Countable maximal separated sets supply a countable net at every positive scale. -/
theorem secondCountable_of_positive_balls [SFinite μ]
    (hpos : ∀ x : X, ∀ r : ℝ, 0 < r → 0 < μ (ball x r)) :
    SecondCountableTopology X := by
  classical
  apply Metric.secondCountable_of_almost_dense_set
  intro ε hε
  obtain ⟨s, hs⟩ := zorn_subset {s : Set X | s.Pairwise (fun x y ↦ ε < dist x y)}
    (fun c hc hchain ↦ by
      refine ⟨⋃₀ c, ?_, fun t ht ↦ subset_sUnion_of_mem ht⟩
      intro x hx y hy hxy
      obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
      obtain ⟨b, hb, hyb⟩ := mem_sUnion.mp hy
      rcases hchain.total ha hb with hab | hba
      · exact hc hb (hab hxa) hyb hxy
      · exact hc ha hxa (hba hyb) hxy)
  refine ⟨s, countable_of_separated hpos ε hε s hs.1, ?_⟩
  intro x
  by_contra! hn
  have hins : (insert x s).Pairwise (fun a b ↦ ε < dist a b) := by
    apply hs.1.insert
    intro y hy _
    exact ⟨hn y hy, by simpa only [dist_comm] using hn y hy⟩
  have hx : x ∈ s := hs.2 hins (subset_insert x s) (mem_insert x s)
  have := hn x hx
  simp only [dist_self] at this
  linarith

/-- Both actual Ahlfors ball inequalities yield second countability, with no compactness premise. -/
theorem secondCountable_of_ahlfors (o : X) (dh c C : ℝ) (hc : 0 < c)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r → ENNReal.ofReal (c * r ^ dh) ≤ μ (ball x r))
    (hupper : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh)) :
    SecondCountableTopology X := by
  have : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh C hupper
  apply secondCountable_of_positive_balls (μ := μ)
  intro x r hr
  exact (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hr dh))).trans_le
    (hlower x r hr)

/-- The diagonal is null under the full positive-dimensional Ahlfors bounds on the source measure. -/
theorem measure_diagonal_eq_zero [BorelSpace X] (o : X) (dh c C : ℝ)
    (hdh : 0 < dh) (hc : 0 < c)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r → ENNReal.ofReal (c * r ^ dh) ≤ μ (ball x r))
    (hupper : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh)) :
    μ.prod μ (diagonal X) = 0 := by
  have : SecondCountableTopology X := secondCountable_of_ahlfors o dh c C hc hlower hupper
  exact AhlforsMeasure.measure_diagonal_of_secondCountable dh C hdh hupper

end BCCK.AhlforsSeparability
