module

public import PAM.OrderedWienerTensor
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Symmetric Hilbert tensor powers

Coordinate permutations are first constructed on the actual algebraic tensor
power by finite presentations and preservation of its product inner product.
Their isometries extend to the actual Hilbert completion. The symmetric power
is their closed common fixed-point subspace, with the inherited tensor norm.
-/

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace PAM.OrderedWienerTensor
universe u
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite deterministic pure-tensor realization before identifying presentations. -/
def realize (n : ℕ) : ((Fin n → H) →₀ ℝ) →ₗ[ℝ] Power H n :=
  Finsupp.linearCombination ℝ (pure H)

/-- The same finite realization with its slots permuted. -/
def permutedRealize {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ((Fin n → H) →₀ ℝ) →ₗ[ℝ] Power H n :=
  Finsupp.linearCombination ℝ (fun h ↦ pure H (h ∘ p))

/-- Simultaneous slot permutations preserve every finite tensor pairing. -/
theorem inner_permutedRealize {n : ℕ} (p : Equiv.Perm (Fin n))
    (c d : (Fin n → H) →₀ ℝ) :
    inner ℝ (permutedRealize H p c) (permutedRealize H p d) =
      inner ℝ (realize H n c) (realize H n d) := by
  simp only [permutedRealize, realize, Finsupp.linearCombination_apply,
    Finsupp.sum_inner, Finsupp.inner_sum, real_inner_smul_left,
    real_inner_smul_right, inner_pure]
  congr 1
  funext h a
  congr 1
  funext k b
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp p (fun i ↦ inner ℝ (k i) (h i))]

/-- Slot permutations preserve the actual deterministic tensor norm. -/
theorem norm_permutedRealize {n : ℕ} (p : Equiv.Perm (Fin n))
    (c : (Fin n → H) →₀ ℝ) : ‖permutedRealize H p c‖ = ‖realize H n c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_permutedRealize]

/-- Permuting slots descends through equality of deterministic finite presentations. -/
theorem permutedRealize_eq_of_realize_eq {n : ℕ} (p : Equiv.Perm (Fin n))
    (c d : (Fin n → H) →₀ ℝ) (hcd : realize H n c = realize H n d) :
    permutedRealize H p c = permutedRealize H p d := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← map_sub, norm_permutedRealize, map_sub, hcd, sub_self, norm_zero]

/-- Actual algebraic slot-permutation isometry, independent of the chosen presentation. -/
def permutation {n : ℕ} (p : Equiv.Perm (Fin n)) : Power H n →ₗᵢ[ℝ] Power H n where
  toFun x := permutedRealize H p (Classical.choose (exists_presentation H x))
  map_add' x y := by
    apply Eq.trans (permutedRealize_eq_of_realize_eq H p _
      (Classical.choose (exists_presentation H x) +
        Classical.choose (exists_presentation H y)) ?_)
    · exact map_add _ _ _
    · change (realize H n) (Classical.choose (exists_presentation H (x + y))) = _
      rw [map_add]
      exact (Classical.choose_spec (exists_presentation H (x + y))).trans
        (congrArg₂ (· + ·) (Classical.choose_spec (exists_presentation H x)).symm
          (Classical.choose_spec (exists_presentation H y)).symm)
  map_smul' r x := by
    apply Eq.trans (permutedRealize_eq_of_realize_eq H p _
      (r • Classical.choose (exists_presentation H x)) ?_)
    · exact map_smul _ _ _
    · change (realize H n) (Classical.choose (exists_presentation H (r • x))) = _
      rw [map_smul]
      exact (Classical.choose_spec (exists_presentation H (r • x))).trans
        (congrArg (r • ·) (Classical.choose_spec (exists_presentation H x)).symm)
  norm_map' x := by
    change ‖permutedRealize H p (Classical.choose (exists_presentation H x))‖ = ‖x‖
    rw [norm_permutedRealize]
    exact congrArg norm (Classical.choose_spec (exists_presentation H x))

/-- Algebraic permutation agrees with every finite tensor presentation. -/
theorem permutation_realize {n : ℕ} (p : Equiv.Perm (Fin n))
    (c : (Fin n → H) →₀ ℝ) :
    permutation H p (realize H n c) = permutedRealize H p c := by
  apply permutedRealize_eq_of_realize_eq H p
  exact Classical.choose_spec (exists_presentation H (realize H n c))

/-- Algebraic permutation has the literal coordinate action on pure tensors. -/
theorem permutation_pure {n : ℕ} (p : Equiv.Perm (Fin n)) (h : Fin n → H) :
    permutation H p (pure H h) = pure H (h ∘ p) := by
  have hf := permutation_realize H p (Finsupp.single h 1)
  simpa only [realize, permutedRealize, Finsupp.linearCombination_single, one_smul] using hf

/-- The coordinate permutation as an isometry of the actual Hilbert completion. -/
def permute {n : ℕ} (p : Equiv.Perm (Fin n)) :
    HilbertPower H n →ₗᵢ[ℝ] HilbertPower H n :=
  ((UniformSpace.Completion.toComplₗᵢ : Power H n →ₗᵢ[ℝ] HilbertPower H n).comp
    (permutation H p)).fromCompletion

/- The same coordinate action persists in the actual Hilbert completion. -/
theorem permute_pureHilbert {n : ℕ} (p : Equiv.Perm (Fin n)) (h : Fin n → H) :
    permute H p (pureHilbert H h) = pureHilbert H (h ∘ p) := by
  rw [permute, pureHilbert, LinearIsometry.fromCompletion_apply_coe]
  change (permutation H p (pure H h) : HilbertPower H n) = _
  rw [permutation_pure]
  rfl

/-- Equality of continuous linear maps follows from equality on pure tensors. -/
theorem continuousLinearMap_ext_pure {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f g : HilbertPower H n →L[ℝ] F)
    (he : ∀ h : Fin n → H, f (pureHilbert H h) = g (pureHilbert H h)) : f = g := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq f.continuous g.continuous) ?_
  intro a
  have ha := mem_span_pure H n a
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨h, rfl⟩ := ha
    exact he h
  | zero => simp
  | add a b _ _ ha hb => simp only [UniformSpace.Completion.coe_add, map_add, ha, hb]
  | smul r a _ ha => simp only [UniformSpace.Completion.coe_smul, map_smul, ha]

/-- The permutations compose with the indexing convention of precomposition. -/
theorem permute_comp {n : ℕ} (p q : Equiv.Perm (Fin n)) (x : HilbertPower H n) :
    permute H p (permute H q x) = permute H (q * p) x := by
  have he := continuousLinearMap_ext_pure H
    ((permute H p).toContinuousLinearMap.comp (permute H q).toContinuousLinearMap)
    (permute H (q * p)).toContinuousLinearMap (fun h ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        permute_pureHilbert]
      rfl)
  exact congrArg (fun f ↦ f x) he

theorem permute_one {n : ℕ} (x : HilbertPower H n) : permute H 1 x = x := by
  have he := continuousLinearMap_ext_pure H (permute H (1 : Equiv.Perm (Fin n))).toContinuousLinearMap
    (ContinuousLinearMap.id ℝ _) (fun h ↦ by
      rw [LinearIsometry.coe_toContinuousLinearMap, permute_pureHilbert]
      rfl)
  exact congrArg (fun f ↦ f x) he

/-- The standard symmetric Hilbert tensor power: the fixed tensors under every
coordinate permutation, with the original completed tensor norm. -/
def symmetricSubmodule (n : ℕ) : Submodule ℝ (HilbertPower H n) where
  carrier := {x | ∀ p : Equiv.Perm (Fin n), permute H p x = x}
  zero_mem' := by intro p; exact map_zero _
  add_mem' := by intro x y hx hy p; rw [map_add, hx p, hy p]
  smul_mem' := by intro r x hx p; rw [map_smul, hx p]

theorem isClosed_symmetricSubmodule (n : ℕ) :
    IsClosed (symmetricSubmodule H n : Set (HilbertPower H n)) := by
  change IsClosed {x | ∀ p : Equiv.Perm (Fin n), permute H p x = x}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun p ↦ isClosed_eq (permute H p).continuous continuous_id)

/-- The complete real Hilbert space of symmetric tensors. -/
abbrev SymmetricPower (n : ℕ) := symmetricSubmodule H n

instance completeSpace_symmetricPower (n : ℕ) : CompleteSpace (SymmetricPower H n) :=
  (isClosed_symmetricSubmodule H n).isComplete.completeSpace_coe

/-- The bounded symmetrization operator on the whole completed tensor power. -/
def average (n : ℕ) : HilbertPower H n →L[ℝ] HilbertPower H n :=
  (Nat.factorial n : ℝ)⁻¹ •
    ∑ p : Equiv.Perm (Fin n), (permute H p).toContinuousLinearMap

theorem average_pureHilbert {n : ℕ} (h : Fin n → H) :
    average H n (pureHilbert H h) = sym H h := by
  simp only [average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, permute_pureHilbert, sym]

theorem permute_average {n : ℕ} (p : Equiv.Perm (Fin n)) (x : HilbertPower H n) :
    permute H p (average H n x) = average H n x := by
  simp only [average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_smul, map_sum, permute_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight p) (fun q ↦ permute H q x)

/-- Symmetrization takes values in the actual complete symmetric Hilbert space. -/
theorem average_mem {n : ℕ} (x : HilbertPower H n) :
    average H n x ∈ symmetricSubmodule H n := fun p ↦ permute_average H p x

theorem sym_mem {n : ℕ} (h : Fin n → H) : sym H h ∈ symmetricSubmodule H n := by
  rw [← average_pureHilbert]
  exact average_mem H _

/-- Symmetrization fixes every symmetric completed tensor. -/
theorem average_eq_self {n : ℕ} (x : SymmetricPower H n) :
    average H n x = x := by
  have hx (p : Equiv.Perm (Fin n)) : permute H p x = x := x.property p
  simp only [average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, hx, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Symmetrizing arbitrary completed tensors is approximated in the actual
tensor norm by finite linear combinations of symmetrized pure tensors. -/
theorem average_mem_closure_span_sym {n : ℕ} (x : HilbertPower H n) :
    average H n x ∈ (Submodule.span ℝ (Set.range (sym H (n := n)))).topologicalClosure := by
  let S := (Submodule.span ℝ (Set.range (sym H (n := n)))).topologicalClosure
  change average H n x ∈ S
  refine UniformSpace.Completion.induction_on x
    ((Submodule.isClosed_topologicalClosure _).preimage (average H n).continuous) ?_
  intro a
  have ha := mem_span_pure H n a
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨h, rfl⟩ := ha
    rw [← pureHilbert, average_pureHilbert]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self h))
  | zero =>
    rw [UniformSpace.Completion.coe_zero, map_zero]
    exact S.zero_mem
  | add a b _ _ ha hb =>
    rw [UniformSpace.Completion.coe_add, map_add]
    exact S.add_mem ha hb
  | smul r a _ ha =>
    rw [UniformSpace.Completion.coe_smul, map_smul]
    exact S.smul_mem r ha

/-- The standard symmetric Hilbert power is exactly the norm-closed linear
span of literal `1/n!` symmetrized pure tensors. No density premise is needed. -/
theorem symmetricSubmodule_eq_closure_span_sym (n : ℕ) :
    symmetricSubmodule H n =
      (Submodule.span ℝ (Set.range (sym H (n := n)))).topologicalClosure := by
  apply le_antisymm
  · intro x hx
    have he : average H n x = x := average_eq_self H (⟨x, hx⟩ : SymmetricPower H n)
    rw [← he]
    exact average_mem_closure_span_sym H x
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨h, rfl⟩
      exact sym_mem H h
    · exact isClosed_symmetricSubmodule H n

end PAM.OrderedWienerTensor
