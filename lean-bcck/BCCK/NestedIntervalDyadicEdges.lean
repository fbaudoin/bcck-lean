module

public import BCCK.NestedInterval
public import BCCK.NestedIntervalDyadicEnergy

/-! # The dyadic edges are the cells of the original nested interval -/

@[expose] public section
open Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

namespace BCCK.NestedIntervalDyadicEnergy

open NestedInterval

/-- The binary address indexes each cell by its left endpoint. -/
def index : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 2^w.length else 0) + index w

theorem index_lt_pow (w : List Bool) : index w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
      rw [index, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

theorem exists_word_index (n k : ℕ) (hk : k < 2^n) :
    ∃ w : List Bool, w.length = n ∧ index w = k := by
  induction n generalizing k with
  | zero =>
      have he : k = 0 := by simp only [pow_zero] at hk; omega
      exact ⟨[], rfl, he.symm⟩
  | succ n ih =>
      by_cases h : k < 2^n
      · obtain ⟨w, hw, he⟩ := ih k h
        exact ⟨false :: w, by simp [hw], by simp [index, he]⟩
      · have hh : k - 2^n < 2^n := by rw [pow_succ] at hk; omega
        obtain ⟨w, hw, he⟩ := ih (k - 2^n) hh
        refine ⟨true :: w, by simp [hw], ?_⟩
        simp only [index, ite_true, hw, he]
        omega

theorem word_eq_affine (w : List Bool) (x : ℝ) :
    word w x = ((index w : ℝ) + x) / (2:ℝ)^w.length := by
  induction w with
  | nil => simp [word, index]
  | cons b w ih =>
      rw [word, map, ih, index, List.length_cons, pow_succ]
      cases b <;> simp <;> field_simp
      ring

theorem word_endpoints (R : ℝ) (w : List Bool) :
    (R * word w 0, R * word w 1) =
      (vertex R w.length (index w), vertex R w.length (index w + 1)) := by
  rw [word_eq_affine, word_eq_affine]
  simp only [add_zero, vertex, step, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

/-- On each expanded interval, the graph edges are exactly both endpoints of
the cells of the original binary iterated-function system at that level. -/
theorem word_edges_eq_grid (R : ℝ) (n : ℕ) :
    {e : ℝ × ℝ | ∃ w : List Bool, w.length = n ∧
      e = (R * word w 0, R * word w 1)} =
    {e : ℝ × ℝ | ∃ k : ℕ, k < 2^n ∧
      e = (vertex R n k, vertex R n (k+1))} := by
  ext e
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨index w, hw ▸ index_lt_pow w, ?_⟩
    simpa only [hw] using word_endpoints R w
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨w, hw, he⟩ := exists_word_index n k hk
    exact ⟨w, hw, by simpa only [hw, he] using (word_endpoints R w).symm⟩

/-- The renormalized pair of child edges traces out exactly the parent edge.
The midpoint is free, and both endpoint values stay fixed. -/
theorem parent_edge_trace {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    IsLeast (Set.range (fun m : ℝ ↦ (a-m)^2/(h/2)+(m-b)^2/(h/2))) ((a-b)^2/h) := by
  obtain ⟨hmin, hle⟩ := two_edge_trace a b
  refine ⟨⟨(a+b)/2, ?_⟩, ?_⟩
  · field_simp [hh.ne']
    ring
  · rintro _ ⟨m, rfl⟩
    have he : (a-b)^2/2 ≤ (a-m)^2+(m-b)^2 := hle ⟨m,rfl⟩
    convert div_le_div_of_nonneg_right he (by positivity : 0 ≤ h/2) using 1 <;>
      field_simp [hh.ne']

end BCCK.NestedIntervalDyadicEnergy
