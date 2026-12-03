module
public import PAM.WickPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Actual variance-scaled Wick polynomial differentiation

The original normalized finite coefficient has derivative the preceding
coefficient, including variance zero. This is a literal scalar derivative,
not an assumed Malliavin differentiation or cylinder-core identification.
-/

@[expose] public section
open scoped BigOperators
noncomputable section
namespace BCCK.WickPolynomialDerivative
open PAM.WickPolynomial

/-- Literal derivative term, with its zero constant-degree case retained. -/
def derivativeTerm (v : ℝ) (p : ℕ × ℕ) (x : ℝ) : ℝ :=
  if p.1 = 0 then 0 else term x v (p.1 - 1, p.2)

/-- Every original finite coefficient term has its actual scalar derivative. -/
theorem hasDerivAt_term (v : ℝ) (p : ℕ × ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ term y v p) (derivativeTerm v p x) x := by
  rcases p with ⟨m, k⟩
  cases m with
  | zero =>
    simpa only [term, derivativeTerm, ite_true, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul] using
      (hasDerivAt_const x ((-v / 2) ^ k / (k.factorial : ℝ)))
  | succ m =>
    simp only [derivativeTerm, Nat.succ_ne_zero, ite_false,
      Nat.succ_sub_one]
    change HasDerivAt (fun y : ℝ ↦ (y ^ (m + 1) / ((m + 1).factorial : ℝ)) *
      ((-v / 2) ^ k / (k.factorial : ℝ)))
      ((x ^ m / (m.factorial : ℝ)) * ((-v / 2) ^ k / (k.factorial : ℝ))) x
    convert (((hasDerivAt_id x).pow (m + 1)).div_const ((m + 1).factorial : ℝ)).mul_const
      ((-v / 2) ^ k / (k.factorial : ℝ)) using 1
    · rfl
    · simp only [id_eq, Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hsucc : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm, hk, hsucc]

/-- The genuine finite derivative sum has precisely the original preceding coefficient. -/
theorem sum_derivativeTerm (v x : ℝ) (n : ℕ) :
    (∑ p ∈ indices (n + 1), derivativeTerm v p x) = coefficient x v n := by
  classical
  let S := (indices (n + 1)).filter (fun p ↦ p.1 ≠ 0)
  have hsub : S ⊆ indices (n + 1) := Finset.filter_subset _ _
  calc
    _ = ∑ p ∈ S, derivativeTerm v p x := by
      symm
      apply Finset.sum_subset hsub
      intro p hp hnot
      have hzero : p.1 = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
      exact ite_eq_left hzero
    _ = ∑ q ∈ indices n, term x v q := by
      apply Finset.sum_bij (fun p _ ↦ (p.1 - 1, p.2))
      · intro p hp
        obtain ⟨hi, hpos⟩ := Finset.mem_filter.mp hp
        apply (mem_indices n _).mpr
        have hdeg := (mem_indices (n + 1) p).mp hi
        omega
      · intro p hp q hq he
        obtain ⟨_, hp0⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hq0⟩ := Finset.mem_filter.mp hq
        apply Prod.ext
        · have hm := congrArg Prod.fst he
          dsimp only at hm
          omega
        · have hk := congrArg (fun r : ℕ × ℕ ↦ r.2) he
          exact hk
      · intro q hq
        refine ⟨(q.1 + 1, q.2), ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          constructor
          · apply (mem_indices (n + 1) _).mpr
            have hdeg := (mem_indices n q).mp hq
            dsimp only
            omega
          · exact Nat.add_one_ne_zero _
        · simp only [Nat.add_sub_cancel]
      · intro p hp
        have hpos := (Finset.mem_filter.mp hp).2
        exact ite_eq_right hpos
    _ = _ := rfl

/-- Actual derivative of every positive normalized Wick coefficient, with ANY variance. -/
theorem hasDerivAt_coefficient (v x : ℝ) (n : ℕ) :
    HasDerivAt (fun y ↦ coefficient y v (n + 1)) (coefficient x v n) x := by
  have hd := HasDerivAt.fun_sum (u := indices (n + 1)) (fun p _ ↦ hasDerivAt_term v p x)
  simpa only [coefficient, sum_derivativeTerm] using hd

/-- The literal scalar derivative has the exact preceding normalized coefficient. -/
theorem deriv_coefficient (v x : ℝ) (n : ℕ) :
    deriv (fun y ↦ coefficient y v (n + 1)) x = coefficient x v n :=
  (hasDerivAt_coefficient v x n).deriv

/-- The zeroth normalized coefficient has derivative zero for every variance. -/
theorem hasDerivAt_coefficient_zero (v x : ℝ) :
    HasDerivAt (fun y ↦ coefficient y v 0) 0 x := by
  simpa only [coefficient_zero] using hasDerivAt_const x (1 : ℝ)

end BCCK.WickPolynomialDerivative
