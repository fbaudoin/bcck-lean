module

public import PAM.OrderedWienerTensor
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Finite collision bounds for chronological tensor approximation

The estimates count repeated time cells and control the actual Hilbert tensor
norm of their sum. They are deterministic approximation results, distinct from
simplex density and literal Picard-kernel identification.
-/

@[expose] public section
open scoped BigOperators
noncomputable section
namespace PAM.OrderedWienerCollision

/-- Fixing an equality of two distinct cell coordinates leaves at most `n-1`
free choices. -/
theorem card_equal_coordinates_le (n m : ℕ) (i j : Fin n) (hij : i ≠ j) :
    Fintype.card {k : Fin n → Fin m // k i = k j} ≤ m ^ (n - 1) := by
  classical
  let f : {k : Fin n → Fin m // k i = k j} → ({k : Fin n // k ≠ j} → Fin m) :=
    fun k l ↦ k.val l.val
  have hf : Function.Injective f := by
    intro k l hkl
    apply Subtype.ext
    funext a
    by_cases ha : a = j
    · subst a
      calc
        k.val j = k.val i := k.property.symm
        _ = l.val i := congrFun hkl ⟨i, hij⟩
        _ = l.val j := l.property
    · exact congrFun hkl ⟨a, ha⟩
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] using hc

/-- The number of noninjective assignments of `n` slots to `m` cells is at most
`n² m^(n-1)`. This uniform bound includes empty and singleton slot families. -/
theorem card_collisions_le (n m : ℕ) :
    (Finset.univ.filter (fun k : Fin n → Fin m ↦ ¬ Function.Injective k)).card ≤
      n * n * m ^ (n - 1) := by
  classical
  let C (i j : Fin n) : Finset (Fin n → Fin m) :=
    if i = j then ∅ else Finset.univ.filter (fun k ↦ k i = k j)
  have hc (i j : Fin n) : (C i j).card ≤ m ^ (n - 1) := by
    by_cases hij : i = j
    · simp only [C, ite_eq_left hij, Finset.card_empty]; exact Nat.zero_le _
    · simp only [C, ite_eq_right hij]
      rw [← Fintype.card_subtype]
      exact card_equal_coordinates_le n m i j hij
  have hs : Finset.univ.filter (fun k : Fin n → Fin m ↦ ¬ Function.Injective k) ⊆
      Finset.univ.biUnion (fun i : Fin n ↦ Finset.univ.biUnion (C i)) := by
    intro k hk
    have hn := (Finset.mem_filter.mp hk).2
    have he := Function.not_injective_iff.mp hn
    obtain ⟨i, j, heq, hne⟩ := he
    apply Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    simp only [C, ite_eq_right hne, Finset.mem_filter, Finset.mem_univ, true_and]
    exact heq
  calc
    _ ≤ (Finset.univ.biUnion (fun i : Fin n ↦ Finset.univ.biUnion (C i))).card :=
      Finset.card_le_card hs
    _ ≤ ∑ i : Fin n, (Finset.univ.biUnion (C i)).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (C i j).card :=
      Finset.sum_le_sum (fun _ _ ↦ Finset.card_biUnion_le)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, m ^ (n - 1) :=
      Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hc i j))
    _ = _ := by simp [mul_assoc]

universe u
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Distinct cell assignments give orthogonal actual tensors when each time
row is orthogonal. The assertion permits covariance-null row vectors. -/
theorem inner_pure_cells_eq_zero {n m : ℕ} (x : Fin n → Fin m → H)
    (ho : ∀ i j k, j ≠ k → inner ℝ (x i j) (x i k) = 0)
    (a b : Fin n → Fin m) (hab : a ≠ b) :
    inner ℝ (OrderedWienerTensor.pureHilbert H (fun i ↦ x i (a i)))
      (OrderedWienerTensor.pureHilbert H (fun i ↦ x i (b i))) = 0 := by
  classical
  have he : ∃ i, a i ≠ b i := by
    by_contra he
    push Not at he
    exact hab (funext he)
  obtain ⟨i, hi⟩ := he
  rw [OrderedWienerTensor.inner_pureHilbert]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ho i (a i) (b i) hi)

/-- Exact deterministic Pythagoras for any finite collection of cell tuples. -/
theorem norm_sum_pure_cells_sq {n m : ℕ} (x : Fin n → Fin m → H)
    (ho : ∀ i j k, j ≠ k → inner ℝ (x i j) (x i k) = 0)
    (S : Finset (Fin n → Fin m)) :
    ‖∑ a ∈ S, OrderedWienerTensor.pureHilbert H (fun i ↦ x i (a i))‖ ^ 2 =
      ∑ a ∈ S, ∏ i, ‖x i (a i)‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro a ha
  rw [inner_sum, Finset.sum_eq_single a]
  · rw [OrderedWienerTensor.inner_pureHilbert]
    simp only [real_inner_self_eq_norm_sq]
  · intro b hb hab
    exact inner_pure_cells_eq_zero H x ho a b (Ne.symm hab)
  · exact fun h ↦ False.elim (h ha)

/-- The actual tensor norm of all repeated-cell terms is bounded by their
number times the uniform cell energy. The bound tends to zero on a uniform
mesh after substituting a cell energy of order `1/m`. -/
theorem norm_collision_sum_sq_le {n m : ℕ} (x : Fin n → Fin m → H)
    (ho : ∀ i j k, j ≠ k → inner ℝ (x i j) (x i k) = 0)
    (E : ℝ) (hE : 0 ≤ E) (he : ∀ i j, ‖x i j‖ ^ 2 ≤ E) :
    ‖∑ a ∈ Finset.univ.filter (fun k : Fin n → Fin m ↦ ¬ Function.Injective k),
        OrderedWienerTensor.pureHilbert H (fun i ↦ x i (a i))‖ ^ 2 ≤
      (n * n * m ^ (n - 1) : ℕ) * E ^ n := by
  classical
  rw [norm_sum_pure_cells_sq H x ho]
  calc
    _ ≤ ∑ _a ∈ Finset.univ.filter (fun k : Fin n → Fin m ↦ ¬ Function.Injective k),
        E ^ n := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        _ ≤ ∏ _i : Fin n, E := Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
          (fun i _ ↦ he i (a i))
        _ = _ := by simp
    _ = ((Finset.univ.filter (fun k : Fin n → Fin m ↦ ¬ Function.Injective k)).card : ℝ) *
        E ^ n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_collisions_le n m)
      (pow_nonneg hE _)

/-- The collision count times the uniform-mesh cell energy is exactly of order `1/m`. -/
theorem uniform_collision_bound_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (C : ℝ) :
    ((n * n * m ^ (n - 1) : ℕ) : ℝ) * (C / (m : ℝ)) ^ n =
      (n : ℝ) ^ 2 * C ^ n / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hm
  have hp : (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * m := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [Nat.cast_mul, Nat.cast_pow, div_pow]
  rw [hp]
  field_simp

/-- Uniform-mesh collision terms vanish at the quantitative squared-norm rate
`n² Cⁿ/m`, with the unchanged deterministic Hilbert tensor norm. -/
theorem norm_collision_sum_sq_le_uniform {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Fin m → H)
    (ho : ∀ i j k, j ≠ k → inner ℝ (x i j) (x i k) = 0)
    (C : ℝ) (hC : 0 ≤ C) (he : ∀ i j, ‖x i j‖ ^ 2 ≤ C / (m : ℝ)) :
    ‖∑ a ∈ Finset.univ.filter (fun k : Fin n → Fin m ↦ ¬ Function.Injective k),
        OrderedWienerTensor.pureHilbert H (fun i ↦ x i (a i))‖ ^ 2 ≤
      (n : ℝ) ^ 2 * C ^ n / (m : ℝ) := by
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  simpa only [uniform_collision_bound_eq hn hm] using
    norm_collision_sum_sq_le H x ho (C / (m : ℝ)) (div_nonneg hC hm0) he

end PAM.OrderedWienerCollision
