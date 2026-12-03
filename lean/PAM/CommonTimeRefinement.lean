module

public import PAM.StochasticRefinement
public import Mathlib.Data.Finset.Sort

/-!
# Common finite time refinements

Every finite endpoint set admits one strictly ordered finite grid. Intervals
whose endpoints belong to that grid are exactly the unions of their contained
adjacent cells. Increments telescope over those cells without any stochastic
assumption. The construction includes empty endpoint sets and zero-length
intervals.
-/

@[expose] public section

open Set
open scoped Classical NNReal BigOperators

namespace PAM.CommonTimeRefinement

/-- A finite endpoint set has a common ordered grid. Zero is inserted so the
construction also applies to an empty endpoint set. Values after n are unused. -/
theorem exists_grid (S : Finset ℝ≥0) :
    ∃ (n : ℕ) (t : ℕ → ℝ≥0), StrictMonoOn t (Iic n) ∧
      ∀ x ∈ S, ∃ k ≤ n, t k = x := by
  classical
  let T := insert 0 S
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  let e : Fin (n + 1) ↪o ℝ≥0 := T.orderEmbOfFin hn
  let t : ℕ → ℝ≥0 := fun k ↦ if hk : k < n + 1 then e ⟨k, hk⟩ else 0
  refine ⟨n, t, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [mem_Iic] at hi hj
    dsimp [t]
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    exact e.strictMono hij
  · intro x hx
    let p := (T.orderIsoOfFin hn).symm ⟨x, Finset.mem_insert_of_mem hx⟩
    refine ⟨p.val, by omega, ?_⟩
    dsimp [t]
    simp only [p.isLt, ite_true]
    exact congrArg Subtype.val ((T.orderIsoOfFin hn).apply_symm_apply _)

/-- On a strictly ordered grid, the cells contained between two grid points
are exactly the half-open index interval between their indices. -/
theorem cells_eq_Ico {n p q : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic n)) (hp : p ≤ n) (hq : q ≤ n) :
    (Finset.range n).filter (fun k ↦ t p ≤ t k ∧ t (k + 1) ≤ t q) =
      Finset.Ico p q := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hk, hpk, hkq⟩
    have h₁ := (ht.le_iff_le hp (show k ≤ n by omega)).mp hpk
    have h₂ := (ht.le_iff_le (show k + 1 ≤ n by omega) hq).mp hkq
    omega
  · rintro ⟨hpk, hkq⟩
    refine ⟨by omega, ?_, ?_⟩
    · exact ht.monotoneOn hp (show k ≤ n by omega) hpk
    · exact ht.monotoneOn (show k + 1 ≤ n by omega) hq (by omega)

/-- An interval increment is the sum over precisely the common-grid cells
contained in the interval. This applies to any real function of time. -/
theorem increment_eq_sum_cells {n : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic n)) {a b : ℝ≥0}
    (ha : ∃ p ≤ n, t p = a) (hb : ∃ q ≤ n, t q = b) (hab : a ≤ b)
    (f : ℝ≥0 → ℝ) :
    f b - f a = ∑ k ∈ (Finset.range n).filter (fun k ↦ a ≤ t k ∧ t (k + 1) ≤ b),
      (f (t (k + 1)) - f (t k)) := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  have hpq := (ht.le_iff_le hp hq).mp hab
  rw [cells_eq_Ico ht hp hq, Finset.sum_Ico_eq_sub _ hpq,
    Finset.sum_range_sub (fun k ↦ f (t k)), Finset.sum_range_sub (fun k ↦ f (t k))]
  ring

/-- No endpoint of the original presentation lies strictly inside one grid
cell. Thus activity at the upper endpoint is equivalent to containing the
whole cell. Both inequalities retain the `(a,b]` convention. -/
theorem active_iff_contains_cell {n k : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic n)) (hk : k < n) {a b : ℝ≥0}
    (ha : ∃ p ≤ n, t p = a) :
    (a < t (k + 1) ∧ t (k + 1) ≤ b) ↔ (a ≤ t k ∧ t (k + 1) ≤ b) := by
  obtain ⟨p, hp, rfl⟩ := ha
  rw [ht.lt_iff_lt hp (show k + 1 ≤ n by omega),
    ht.le_iff_le hp (show k ≤ n by omega)]
  exact and_congr_left (fun _ ↦ Nat.lt_succ_iff)

/-- The contained-cell subdivision also preserves the entire elementary
process pointwise, including both interval boundaries. -/
theorem step_eq_sum_cells {Ω : Type*} {n : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic n)) {a b : ℝ≥0}
    (ha : ∃ p ≤ n, t p = a) (hb : ∃ q ≤ n, t q = b) (hab : a ≤ b)
    (H : Ω → ℝ) :
    PredictableStep.step a b H = fun s ω ↦
      ∑ k ∈ (Finset.range n).filter (fun k ↦ a ≤ t k ∧ t (k + 1) ≤ b),
        PredictableStep.step (t k) (t (k + 1)) H s ω := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  have hpq := (ht.le_iff_le hp hq).mp hab
  rw [cells_eq_Ico ht hp hq]
  have hmono : MonotoneOn (fun k ↦ t (p + k)) (Iic (q - p)) := by
    intro i hi j hj hij
    exact ht.monotoneOn (by simp only [mem_Iic] at hi ⊢; omega)
      (by simp only [mem_Iic] at hj ⊢; omega) (by omega)
  have h := StochasticRefinement.step_refine (fun k ↦ t (p + k)) (q - p) hmono H
  simp only [Nat.add_zero, Nat.add_sub_of_le hpq] at h
  rw [h]
  funext s ω
  exact (Finset.sum_Ico_eq_sum_range
    (fun k ↦ PredictableStep.step (t k) (t (k + 1)) H s ω) p q).symm

end PAM.CommonTimeRefinement
