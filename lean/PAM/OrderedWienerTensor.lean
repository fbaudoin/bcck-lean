module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Deterministic Hilbert tensor powers and elementary symmetrization

The algebraic powers carry the actual product inner product and are completed
in that norm. Permutation averages below use the exact factorial normalization.
No stochastic integral, density theorem or chaos identification is assumed.
-/

@[expose] public section

open scoped TensorProduct BigOperators

noncomputable section

namespace PAM.OrderedWienerTensor

universe u

/-- Bundled real inner-product space, used to construct tensor powers recursively. -/
structure Space where
  Carrier : Type u
  normed : NormedAddCommGroup Carrier
  ip : InnerProductSpace ℝ Carrier

attribute [instance] Space.normed Space.ip

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual algebraic Hilbert tensor power, including its scalar order zero. -/
def powerSpace : ℕ → Space.{u}
  | 0 =>
    let f := (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ)
    { Carrier := ULift.{u} ℝ
      normed := NormedAddCommGroup.induced _ _ f f.injective
      ip := InnerProductSpace.induced f }
  | n + 1 =>
    { Carrier := H ⊗[ℝ] (powerSpace n).Carrier
      normed := inferInstance
      ip := inferInstance }

/-- The algebraic tensor power with the product inner product. -/
abbrev Power (n : ℕ) := (powerSpace H n).Carrier

/-- The completed deterministic Hilbert tensor power. -/
abbrev HilbertPower (n : ℕ) := UniformSpace.Completion (Power H n)

/-- A pure tensor in the algebraic power. -/
def pure : {n : ℕ} → (Fin n → H) → Power H n
  | 0, _ => ULift.up 1
  | n + 1, h => h 0 ⊗ₜ[ℝ] pure (fun i : Fin n ↦ h i.succ)

/-- The pure-tensor inner product is exactly the product of its slot pairings. -/
theorem inner_pure {n : ℕ} (h k : Fin n → H) :
    inner ℝ (pure H h) (pure H k) = ∏ i, inner ℝ (h i) (k i) := by
  induction n with
  | zero =>
    change (1 : ℝ) * 1 = _
    simp
  | succ n ih =>
    change inner ℝ (h 0 ⊗ₜ[ℝ] pure H (fun i : Fin n ↦ h i.succ))
      (k 0 ⊗ₜ[ℝ] pure H (fun i : Fin n ↦ k i.succ)) = _
    rw [TensorProduct.inner_tmul, ih, Fin.prod_univ_succ]

/-- A pure tensor regarded in the actual Hilbert completion. -/
def pureHilbert {n : ℕ} (h : Fin n → H) : HilbertPower H n := pure H h

/-- Completing the tensor norm preserves the exact pure-tensor pairings. -/
theorem inner_pureHilbert {n : ℕ} (h k : Fin n → H) :
    inner ℝ (pureHilbert H h) (pureHilbert H k) = ∏ i, inner ℝ (h i) (k i) := by
  exact (UniformSpace.Completion.inner_coe _ _).trans (inner_pure H h k)

/-- The symmetrized pure tensor with the manuscript's `1/n!`. -/
def sym {n : ℕ} (h : Fin n → H) : HilbertPower H n :=
  (Nat.factorial n : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), pureHilbert H (h ∘ p)

/-- Exact pairings of permutation averages before any time-slot orthogonality is used. -/
theorem inner_sym {n : ℕ} (h k : Fin n → H) :
    inner ℝ (sym H h) (sym H k) =
      (Nat.factorial n : ℝ)⁻¹ * (Nat.factorial n : ℝ)⁻¹ *
        ∑ p : Equiv.Perm (Fin n), ∑ q : Equiv.Perm (Fin n),
          ∏ i, inner ℝ (h (p i)) (k (q i)) := by
  rw [sym, sym, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  rw [sum_inner]
  simp_rw [inner_sum, inner_pureHilbert]
  simp only [Function.comp_apply]
  ring

/-- Distinct permutations have a vanishing contraction if different time slots
are orthogonal across the two deterministic families. -/
theorem inner_permuted_eq_zero {n : ℕ} (h k : Fin n → H)
    (hc : ∀ i j, i ≠ j → inner ℝ (h i) (k j) = 0)
    (p q : Equiv.Perm (Fin n)) (hpq : p ≠ q) :
    inner ℝ (pureHilbert H (h ∘ p)) (pureHilbert H (k ∘ q)) = 0 := by
  classical
  have hi : ∃ i, p i ≠ q i := by
    by_contra hn
    push Not at hn
    exact hpq (Equiv.ext hn)
  obtain ⟨i, hi⟩ := hi
  rw [inner_pureHilbert]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hc _ _ hi)

/-- Applying one common permutation leaves the product contraction unchanged. -/
theorem inner_permuted_self {n : ℕ} (h k : Fin n → H)
    (p : Equiv.Perm (Fin n)) :
    inner ℝ (pureHilbert H (h ∘ p)) (pureHilbert H (k ∘ p)) =
      ∏ i, inner ℝ (h i) (k i) := by
  rw [inner_pureHilbert]
  exact Equiv.prod_comp p (fun i ↦ inner ℝ (h i) (k i))

/-- The exact all-order factorial pairing of symmetrized ordered tensors.
The zero cross contractions are the deterministic disjoint-time condition. -/
theorem factorial_mul_inner_sym {n : ℕ} (h k : Fin n → H)
    (hc : ∀ i j, i ≠ j → inner ℝ (h i) (k j) = 0) :
    (Nat.factorial n : ℝ) * inner ℝ (sym H h) (sym H k) =
      ∏ i, inner ℝ (h i) (k i) := by
  classical
  have hsum (p : Equiv.Perm (Fin n)) :
      (∑ q : Equiv.Perm (Fin n), inner ℝ
        (pureHilbert H (h ∘ p)) (pureHilbert H (k ∘ q))) =
          ∏ i, inner ℝ (h i) (k i) := by
    rw [Finset.sum_eq_single p]
    · exact inner_permuted_self H h k p
    · intro q _ hq
      exact inner_permuted_eq_zero H h k hc p q (Ne.symm hq)
    · simp
  have hi : inner ℝ (sym H h) (sym H k) =
      (Nat.factorial n : ℝ)⁻¹ * (Nat.factorial n : ℝ)⁻¹ *
        ((Nat.factorial n : ℝ) * ∏ i, inner ℝ (h i) (k i)) := by
    rw [sym, sym, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    rw [sum_inner]
    simp_rw [inner_sum]
    simp_rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hi]
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

/-- The exact `n!` energy normalization, in the completed Hilbert tensor norm. -/
theorem factorial_mul_norm_sym_sq {n : ℕ} (h : Fin n → H)
    (hc : ∀ i j, i ≠ j → inner ℝ (h i) (h j) = 0) :
    (Nat.factorial n : ℝ) * ‖sym H h‖ ^ 2 = ∏ i, ‖h i‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using factorial_mul_inner_sym H h h hc

/-- Pure tensors span the actual algebraic tensor power. -/
theorem mem_span_pure (n : ℕ) (x : Power H n) :
    x ∈ Submodule.span ℝ (Set.range (pure H (n := n))) := by
  induction n with
  | zero =>
    let h : Fin 0 → H := Fin.elim0
    have hs := (Submodule.span ℝ (Set.range (pure H (n := 0)))).smul_mem x.down
      (Submodule.subset_span (Set.mem_range_self h))
    convert hs using 1
    apply ULift.ext
    change x.down = x.down * 1
    simp
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hb := ih b
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨h, rfl⟩ := hb
        exact Submodule.subset_span ⟨Fin.cons a h, rfl⟩
      | zero =>
        rw [TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      | add b c _ _ hb hc =>
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hb hc
      | smul r b _ hb =>
        rw [TensorProduct.tmul_smul]
        exact Submodule.smul_mem _ r hb
    | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- Every algebraic tensor has a finite pure-tensor presentation. -/
theorem exists_presentation {n : ℕ} (x : Power H n) :
    ∃ c : (Fin n → H) →₀ ℝ, c.linearCombination ℝ (pure H) = x :=
  Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_pure H n x)

end PAM.OrderedWienerTensor
