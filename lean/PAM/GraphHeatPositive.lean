module

public import PAM.ClockHeatKernel
public import Mathlib.Logic.Relation

/-!
# Strict heat positivity from actual positive-conductance paths

Connectivity is expressed by finite paths of positive original conductances.
The original transition powers and their Poisson mixture prove heat positivity;
no positivity of the heat kernel or of a path probability is assumed.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Classical

noncomputable section

namespace PAM.GraphHeatPositive

variable {V : Type*} (G : LocallyFiniteGraph.WeightedGraph V)

/-- Reachability by finitely many positive original conductances, including the empty path. -/
def Reachable (x y : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ 0 < G.conductance a b) x y

/-- Original weighted-graph connectedness, expressed by positive-conductance finite paths. -/
def Connected : Prop := ∀ x y : V, Reachable G x y

/-- Permitting positive loops does not change reachability in the manuscript's loopless graph. -/
theorem reachable_iff_loopless (x y : V) : Reachable G x y ↔
    Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < G.conductance a b) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail b c h hbc ih =>
      by_cases he : b = c
      · subst c
        exact ih
      · exact ih.tail ⟨he, hbc⟩
  · intro h
    exact Relation.ReflTransGen.mono
      (fun a b (hab : a ≠ b ∧ 0 < G.conductance a b) ↦ hab.2) x y h

/-- The structural connectivity premise is exactly connectedness by positive nonloop edges. -/
theorem connected_iff_loopless : Connected G ↔ ∀ x y : V,
    Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < G.conductance a b) x y :=
  forall_congr' (fun x ↦ forall_congr' (fun y ↦ reachable_iff_loopless G x y))

/-- The original discrete transition probability, read from the existing bounded operator. -/
def probability (n : ℕ) (x y : V) : ℝ :=
  (((G.boundedTransitionOperator ^ n) (lp.single ∞ y (1 : ℂ))) x).re

/-- The empty discrete path has its original Kronecker probability. -/
theorem probability_zero (x y : V) : probability G 0 x y = if x = y then 1 else 0 := by
  classical
  simp only [probability, pow_zero, one_apply_eq_self, lp.single_apply]
  by_cases h : x = y <;> simp [h]

/-- One more original transition gives the actual finite row recursion. -/
theorem probability_succ (n : ℕ) (x y : V) :
    probability G (n + 1) x y =
      ∑ z ∈ G.neighbors x, G.transition x z * probability G n z y := by
  rw [probability, pow_succ', mul_apply_eq_comp,
    G.boundedTransitionOperator_apply]
  simp only [LocallyFiniteGraph.WeightedGraph.transitionAction, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, probability]

/-- Every original discrete transition probability is nonnegative. -/
theorem probability_nonneg (n : ℕ) (x y : V) : 0 ≤ probability G n x y := by
  induction n generalizing x with
  | zero => rw [probability_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [probability_succ]
    exact Finset.sum_nonneg (fun z _ ↦ mul_nonneg (G.transition_nonneg x z) (ih z))

/-- A positive-conductance path yields a strictly positive transition power. -/
theorem exists_probability_pos {x y : V} (h : Reachable G x y) :
    ∃ n : ℕ, 0 < probability G n x y := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp [probability_zero]⟩
  | @head a b hab hby ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [probability_succ]
    have hb : b ∈ G.neighbors a := (G.mem_neighbors a b).mpr (ne_of_gt hab)
    exact (mul_pos (div_pos hab (G.mass_pos a)) hn).trans_le
      (Finset.single_le_sum (fun z _ ↦ mul_nonneg (G.transition_nonneg a z)
        (probability_nonneg G n z y)) hb)

/-- Every reachable pair has a strictly positive original physical heat kernel at positive time. -/
theorem heatKernel_pos {x y : V} (h : Reachable G x y) (t : ℝ≥0) (ht : 0 < t) :
    0 < G.heatKernel t x y := by
  classical
  obtain ⟨n, hn⟩ := exists_probability_pos G h
  have hs := Complex.reCLM.hasSum
    (GraphPoissonization.hasSum_heat G t x (lp.single ∞ y (1 : ℂ)))
  have hseries : HasSum (fun m : ℕ ↦
      (Real.exp (-(t : ℝ)) * (t : ℝ) ^ m / m.factorial) * probability G m x y)
      (G.heatKernel t x y * G.mass y) := by
    have he : (G.boundedHeatOperator t (lp.single ∞ y (1 : ℂ)) x).re =
        G.heatKernel t x y * G.mass y := by
      rw [G.boundedHeatOperator_apply, tsum_eq_single y]
      · simp [lp.single_apply]
      · intro z hz
        simp [lp.single_apply, hz]
    simpa only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, probability, he] using hs
  have hnonneg (m : ℕ) : 0 ≤
      (Real.exp (-(t : ℝ)) * (t : ℝ) ^ m / m.factorial) * probability G m x y :=
    mul_nonneg (by positivity) (probability_nonneg G m x y)
  have hp : 0 < (Real.exp (-(t : ℝ)) * (t : ℝ) ^ n / n.factorial) *
      probability G n x y := by
    apply mul_pos _ hn
    exact div_pos (mul_pos (Real.exp_pos _) (pow_pos ht n)) (by positivity)
  have hle := hseries.summable.le_tsum n (fun m _ ↦ hnonneg m)
  rw [hseries.tsum_eq] at hle
  exact (mul_pos_iff_of_pos_right (G.mass_pos y)).mp (hp.trans_le hle)

variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- A reachable vertex has positive probability under the actual constructed common path. -/
theorem position_probability_pos {x y : V} (h : Reachable G x y)
    (t : ℝ≥0) (ht : 0 < t) :
    0 < ClockGraphWalk.law G x {z | ClockGraphWalk.position t z = y} := by
  rw [ClockHeatKernel.position_singleton]
  exact ENNReal.ofReal_pos.mpr (mul_pos (heatKernel_pos G h t ht) (G.mass_pos y))

end PAM.GraphHeatPositive
