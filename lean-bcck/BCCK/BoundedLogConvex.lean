module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! # Bounded nonnegative log-convex sequences decrease

The proof includes zero values. A strict increase at the first step would
force a geometric lower bound and contradict the actual uniform bound. This
scalar result supports positive-form contractions without spectral calculus.
-/

@[expose] public section
open Filter
open scoped Topology
namespace BCCK.BoundedLogConvex

theorem first_le (a : ℕ → ℝ) (hn : ∀ n, 0 ≤ a n)
    (hl : ∀ n, a (n+1)^2 ≤ a n * a (n+2))
    (M : ℝ) (hb : ∀ n, a n ≤ M) : a 1 ≤ a 0 := by
  by_contra! hbad
  have h0 : 0 < a 0 := by
    by_contra! hz
    have he : a 0 = 0 := le_antisymm hz (hn 0)
    have h := hl 0
    norm_num [he] at h
    nlinarith
  let r := a 1 / a 0
  have hr : 1 < r := (one_lt_div h0).mpr hbad
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hrat : ∀ n, 0 < a n ∧ r*a n ≤ a (n+1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨h0, ?_⟩
      dsimp only [r]
      rw [div_mul_cancel₀ _ h0.ne']
    | succ n ih =>
      have hp : 0 < a (n+1) := (mul_pos hr0 ih.1).trans_le ih.2
      refine ⟨hp, ?_⟩
      have hm := mul_le_mul_of_nonneg_left ih.2 hp.le
      have hh := hl n
      have hx : a n * (r*a (n+1)) ≤ a n * a (n+2) := by
        calc
          _ = a (n+1) * (r*a n) := by ring
          _ ≤ a (n+1)^2 := by simpa only [pow_two] using hm
          _ ≤ _ := hh
      exact le_of_mul_le_mul_left hx ih.1
  have hpow : ∀ n, a 0*r^n ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = r*(a 0*r^n) := by rw [pow_succ]; ring
        _ ≤ r*a n := mul_le_mul_of_nonneg_left ih hr0.le
        _ ≤ _ := (hrat n).2
  have he : ∀ᶠ n : ℕ in atTop, M/a 0 < r^n :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop _)
  obtain ⟨n,hn'⟩ := he.exists
  have hm : M < a 0*r^n := by
    have h := (div_lt_iff₀ h0).mp hn'
    simpa only [mul_comm] using h
  exact (not_lt_of_ge ((hpow n).trans (hb n))) hm

theorem antitone (a : ℕ → ℝ) (hn : ∀ n, 0 ≤ a n)
    (hl : ∀ n, a (n+1)^2 ≤ a n*a (n+2))
    (M : ℝ) (hb : ∀ n, a n ≤ M) : Antitone a := by
  apply antitone_nat_of_succ_le
  intro n
  simpa only [Nat.add_zero, Nat.add_comm n 1] using
    first_le (fun m ↦ a (n+m)) (fun m ↦ hn (n+m))
      (fun m ↦ by simpa only [Nat.add_assoc] using hl (n+m)) M (fun m ↦ hb (n+m))
end BCCK.BoundedLogConvex
