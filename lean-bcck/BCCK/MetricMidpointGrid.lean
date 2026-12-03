module
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic

/-! # Exact finite metric segments by repeated midpoint insertion -/

@[expose] public section
noncomputable section

namespace BCCK.MetricMidpointGrid
variable {X : Type*} [MetricSpace X]

/-- A metric midpoint operation carries both endpoint distances. -/
def IsMidpoint (M : X → X → X) : Prop :=
  ∀ x y, dist x (M x y) = dist x y/2 ∧ dist (M x y) y = dist x y/2

variable (M : X → X → X) (hM : IsMidpoint M) (x y : X)

/-- The first (2^n+1) entries of each row form the level-n dyadic grid. -/
def grid : ℕ → ℕ → X
  | 0, i => if i = 0 then x else y
  | n+1, i => if i%2 = 0 then grid n (i/2)
      else M (grid n (i/2)) (grid n (i/2+1))

omit [MetricSpace X] in
theorem grid_even (n j : ℕ) : grid M x y (n+1) (2*j) = grid M x y n j := by
  have h : 2*j%2 = 0 := by omega
  have h' : 2*j/2 = j := by omega
  simp only [grid,ite_eq_left h,h']

omit [MetricSpace X] in
theorem grid_odd (n j : ℕ) :
    grid M x y (n+1) (2*j+1) = M (grid M x y n j) (grid M x y n (j+1)) := by
  have h : (2*j+1)%2 ≠ 0 := by omega
  have h' : (2*j+1)/2 = j := by omega
  simp only [grid,ite_eq_right h,h']

omit [MetricSpace X] in
theorem grid_zero (n : ℕ) : grid M x y n 0 = x := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    have h := grid_even M x y n 0
    simpa only [mul_zero,ih] using h

omit [MetricSpace X] in
theorem grid_last (n : ℕ) : grid M x y n (2^n) = y := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [pow_succ',grid_even,ih]

def spacing (n : ℕ) : ℝ := dist x y/(2:ℝ)^n

theorem spacing_succ (n : ℕ) : spacing x y (n+1) = spacing x y n/2 := by
  unfold spacing
  rw [pow_succ,div_mul_eq_div_div]

include hM in
/-- Every actual adjacent pair has exactly the expected spacing. -/
theorem adjacent (n i : ℕ) (hi : i < 2^n) :
    dist (grid M x y n i) (grid M x y n (i+1)) = spacing x y n := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by simpa using hi
    subst i
    simp [grid,spacing]
  | succ n ih =>
    let j := i/2
    have hj : j < 2^n := by
      rw [pow_succ'] at hi
      dsimp [j]
      omega
    rw [spacing_succ]
    by_cases h : i%2 = 0
    · have he : grid M x y (n+1) i = grid M x y n j := by
        calc
          _ = grid M x y (n+1) (2*j) := congrArg (grid M x y (n+1)) (by dsimp [j]; omega)
          _ = _ := grid_even M x y n j
      have hf : grid M x y (n+1) (i+1) = M (grid M x y n j) (grid M x y n (j+1)) := by
        calc
          _ = grid M x y (n+1) (2*j+1) := congrArg (grid M x y (n+1)) (by dsimp [j]; omega)
          _ = _ := grid_odd M x y n j
      rw [he,hf,(hM _ _).1,ih j hj]
    · have he : grid M x y (n+1) i = M (grid M x y n j) (grid M x y n (j+1)) := by
        calc
          _ = grid M x y (n+1) (2*j+1) := congrArg (grid M x y (n+1)) (by dsimp [j]; omega)
          _ = _ := grid_odd M x y n j
      have hf : grid M x y (n+1) (i+1) = grid M x y n (j+1) := by
        calc
          _ = grid M x y (n+1) (2*(j+1)) := congrArg (grid M x y (n+1)) (by dsimp [j]; omega)
          _ = _ := grid_even M x y n (j+1)
      rw [he,hf,(hM _ _).2,ih j hj]

include hM in
private theorem dist_add_le (n i k : ℕ) (h : i+k ≤ 2^n) :
    dist (grid M x y n i) (grid M x y n (i+k)) ≤ (k:ℝ)*spacing x y n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' : i+k < 2^n := by omega
    rw [Nat.add_succ]
    calc
      _ ≤ dist (grid M x y n i) (grid M x y n (i+k)) +
          dist (grid M x y n (i+k)) (grid M x y n (i+k+1)) := dist_triangle _ _ _
      _ ≤ (k:ℝ)*spacing x y n + spacing x y n :=
        add_le_add (ih h'.le) (adjacent M hM x y n (i+k) h').le
      _ = _ := by rw [Nat.cast_succ]; ring

include hM in
theorem dist_le (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2^n) :
    dist (grid M x y n i) (grid M x y n j) ≤ ((j:ℝ)-(i:ℝ))*spacing x y n := by
  have h := dist_add_le M hM x y n i (j-i) (by omega)
  rw [show i+(j-i)=j by omega,Nat.cast_sub hij] at h
  exact h

include hM in
/-- Every ordered pair in the grid realizes the exact metric segment distance. -/
theorem dist_eq (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2^n) :
    dist (grid M x y n i) (grid M x y n j) = ((j:ℝ)-(i:ℝ))*spacing x y n := by
  apply (dist_le M hM x y n i j hij hj).antisymm
  have h₁ := dist_le M hM x y n 0 i (Nat.zero_le _) (hij.trans hj)
  have h₂ := dist_le M hM x y n j (2^n) hj le_rfl
  rw [grid_zero,Nat.cast_zero,sub_zero] at h₁
  rw [grid_last,Nat.cast_pow,Nat.cast_ofNat] at h₂
  have h := (dist_triangle x (grid M x y n i) y).trans
    (add_le_add_right (dist_triangle (grid M x y n i) (grid M x y n j) y) _)
  have he : (2:ℝ)^n*spacing x y n = dist x y := by
    unfold spacing
    exact mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))
  linarith

end BCCK.MetricMidpointGrid
