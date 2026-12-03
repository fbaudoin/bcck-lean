module

public import PAM.OrderedWienerSymmetric
public import PAM.OrderedWienerFirst
public import Mathlib.Order.Preorder.Finite

/-!
# Factorial normalization for tensors on different chronological grids

Chronology forbids a nonzero crossing contraction. Consequently every
nonidentity permutation contraction vanishes even when the two time grids
are different. The factorial normalization below is genuinely bilinear.
-/

@[expose] public section

open scoped BigOperators
noncomputable section

namespace PAM.OrderedWienerTensor

/-- A contraction matrix without crossing nonzero entries has only the
identity permutation contributing to its ordered permanent. -/
theorem prod_permuted_eq_zero_of_noCross {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hc : ∀ i j k l, i < j → k < l → w i l ≠ 0 → w j k = 0)
    (p q : Equiv.Perm (Fin n)) (hpq : p ≠ q) : ∏ i, w (p i) (q i) = 0 := by
  classical
  by_contra hp
  have hn (i : Fin n) : w (p i) (q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
  have hm : StrictMono (fun j ↦ q (p.symm j)) := by
    intro i j hij
    have hne : q (p.symm i) ≠ q (p.symm j) :=
      fun he ↦ (ne_of_lt hij) (p.symm.injective (q.injective he))
    by_contra hnot
    have hlt : q (p.symm j) < q (p.symm i) := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
    have hz := hc i j (q (p.symm j)) (q (p.symm i)) hij hlt
      (by simpa only [Equiv.apply_symm_apply] using hn (p.symm i))
    exact hn (p.symm j) (by simpa only [Equiv.apply_symm_apply] using hz)
  apply hpq
  apply Equiv.ext
  intro i
  have he := congrFun hm.eq_id (p i)
  simpa only [Equiv.symm_apply_apply, id_eq] using he.symm

universe u
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact all-order factorial normalization from the no-crossing condition.
Unlike pairwise cross-slot orthogonality this applies to different grids. -/
theorem factorial_mul_inner_sym_of_noCross {n : ℕ} (h k : Fin n → H)
    (hc : ∀ i j a b, i < j → a < b →
      inner ℝ (h i) (k b) ≠ 0 → inner ℝ (h j) (k a) = 0) :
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
      rw [inner_pureHilbert]
      exact prod_permuted_eq_zero_of_noCross (fun i j ↦ inner ℝ (h i) (k j)) hc p q (Ne.symm hq)
    · simp
  have hi : inner ℝ (sym H h) (sym H k) =
      (Nat.factorial n : ℝ)⁻¹ * (Nat.factorial n : ℝ)⁻¹ *
        ((Nat.factorial n : ℝ) * ∏ i, inner ℝ (h i) (k i)) := by
    rw [sym, sym, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    rw [sum_inner]
    simp_rw [inner_sum, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hi]
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

end PAM.OrderedWienerTensor

namespace PAM.OrderedWienerChronologicalTensor

open MeasureTheory
open scoped NNReal

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Two chronological interval families cannot have two crossing nonzero
coordinate contractions. Signed covariance and degenerate intervals are allowed. -/
theorem cutoff_noCross {n : ℕ} (a b c d : Fin n → ℝ≥0) (y z : Fin n → V)
    (hsep : ∀ i j, i < j → b i ≤ a j)
    (ksep : ∀ i j, i < j → d i ≤ c j) :
    ∀ i j k l, i < j → k < l →
      inner ℝ (OrderedWienerFirst.cutoff G N (a i) (b i) (y i))
        (OrderedWienerFirst.cutoff G N (c l) (d l) (z l)) ≠ 0 →
      inner ℝ (OrderedWienerFirst.cutoff G N (a j) (b j) (y j))
        (OrderedWienerFirst.cutoff G N (c k) (d k) (z k)) = 0 := by
  intro i j k l hij hkl hn
  have hlt : c l < b i := lt_of_not_ge (fun hbc ↦ hn
    (OrderedWienerFirst.inner_cutoff_of_separated G N _ _ _ _ hbc _ _))
  rw [real_inner_comm]
  exact OrderedWienerFirst.inner_cutoff_of_separated G N _ _ _ _
    ((ksep k l hkl).trans ((le_of_lt hlt).trans (hsep i j hij))) _ _

/-- Exact `n!` pairing for arbitrary pairs of chronological coordinate rectangles,
including unequal grids, original masses and signed spatial covariances. -/
theorem factorial_mul_inner_sym_cutoff {n : ℕ} (a b c d : Fin n → ℝ≥0)
    (y z : Fin n → V) (hsep : ∀ i j, i < j → b i ≤ a j)
    (ksep : ∀ i j, i < j → d i ≤ c j) :
    (Nat.factorial n : ℝ) * inner ℝ
      (OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N)
        (fun i ↦ OrderedWienerFirst.cutoff G N (a i) (b i) (y i)))
      (OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N)
        (fun i ↦ OrderedWienerFirst.cutoff G N (c i) (d i) (z i))) =
      ∏ i, inner ℝ (OrderedWienerFirst.cutoff G N (a i) (b i) (y i))
        (OrderedWienerFirst.cutoff G N (c i) (d i) (z i)) := by
  exact OrderedWienerTensor.factorial_mul_inner_sym_of_noCross _ _ _
    (cutoff_noCross G N a b c d y z hsep ksep)

end PAM.OrderedWienerChronologicalTensor
