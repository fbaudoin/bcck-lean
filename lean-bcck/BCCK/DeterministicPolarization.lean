module
public import BCCK.HilbertSymmetrization
public import BCCK.SymmetricBinaryTapes
public import PAM.WienerDiagonalTensor
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
/-! # Deterministic diagonal totality in the full original symmetric Hilbert power

Finite inclusion-exclusion cancels non-surjective slot maps. The survivors are
actual permutations, so every symmetrized pure tape is an algebraic linear
combination of repeated diagonal tensors. Completion induction then proves full
diagonal-span density. No Gaussian law, basis, sample space, probability measure,
completeness of the original inner-product space, or density premise is used.
-/
@[expose] public section
open Finset Fintype UniformSpace
open scoped TensorProduct BigOperators
noncomputable section
namespace BCCK.DeterministicPolarization

variable {H E : Type*} [AddCommMonoid H] [Module ℝ H]
  [AddCommGroup E] [Module ℝ E]

/-- Finite inclusion-exclusion keeps precisely the surjective slot maps. -/
theorem multilinear_polarization (n : ℕ) (f : (Fin n → H) →ₘₗ[ℝ] E) (w : Fin n → H) :
    (∑ r ∈ (univ : Finset (Fin n → Fin n)).filter Function.Surjective, f (w ∘ r)) =
      ∑ S : Finset (Fin n), (-1 : ℤ)^S.card • f (fun _ ↦ ∑ i ∈ Sᶜ, w i) := by
  classical
  let A : Fin n → Finset (Fin n → Fin n) := fun i ↦
    univ.filter (fun r ↦ i ∉ Set.range r)
  have hSurj : (univ : Finset (Fin n)).inf (fun i ↦ (A i)ᶜ) =
      univ.filter Function.Surjective := by
    ext r
    simp only [Finset.mem_inf, Finset.mem_univ, true_implies, mem_compl,
      A, mem_filter, true_and, not_not, Function.Surjective, Set.mem_range]
  rw [← hSurj, Finset.inclusion_exclusion_sum_inf_compl]
  have hSet (S : Finset (Fin n)) : S.inf A = piFinset (fun _ : Fin n ↦ Sᶜ) := by
    ext r
    simp only [Finset.mem_inf, A, mem_filter, mem_univ, true_and, mem_piFinset,
      mem_compl, Set.mem_range, not_exists]
    aesop
  simp only [Finset.powerset_univ, hSet]
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  exact (f.map_sum_finset (fun (_ : Fin n) j ↦ w j) (fun _ ↦ Sᶜ)).symm

omit [Module ℝ E] in
/-- Surjective finite endomaps are exactly actual coordinate permutations. -/
theorem sum_surjective_eq_sum_perm (n : ℕ) (g : (Fin n → Fin n) → E) :
    (∑ r ∈ (univ : Finset (Fin n → Fin n)).filter Function.Surjective, g r) =
      ∑ q : Equiv.Perm (Fin n), g q := by
  classical
  let e (r : Fin n → Fin n) (hr : r ∈ univ.filter Function.Surjective) :=
    Equiv.ofBijective r ((Fintype.bijective_iff_surjective_and_card r).mpr
      ⟨(mem_filter.mp hr).2,rfl⟩)
  refine Finset.sum_bij e (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro r hr s hs he
    funext i
    exact congrArg (fun q : Equiv.Perm (Fin n) ↦ q i) he
  · intro q _
    refine ⟨q,mem_filter.mpr ⟨mem_univ _,q.surjective⟩,?_⟩
    ext i
    rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open PAM.OrderedWienerTensor

/-- The actual symmetrized pure tensor is an honest multilinear map. -/
def projectedPure (n : ℕ) : (Fin n → V) →ₘₗ[ℝ] SymmetricPower V n :=
  ((HilbertSymmetrization.projection V n).toLinearMap.comp
    (Completion.toComplₗᵢ : Power V n →ₗᵢ[ℝ] HilbertPower V n).toLinearMap).compMultilinearMap
      (pureMultilinear V n)

/-- The multilinear map is exactly the existing symmetric projection of a pure tape. -/
theorem projectedPure_apply (n : ℕ) (w : Fin n → V) :
    projectedPure n w = HilbertSymmetrization.projection V n (pureHilbert V w) := rfl

/-- A repeated vector retains the actual unscaled diagonal convention. -/
theorem projectedPure_diagonal (n : ℕ) (h : V) :
    projectedPure n (fun _ ↦ h) = PAM.WienerDiagonalTensor.diagonal V n h := by
  apply Subtype.ext
  rw [projectedPure_apply,HilbertSymmetrization.projection_pure]
  rfl

/-- Actual permutations preserve the symmetrized pure tape. -/
theorem projectedPure_perm (n : ℕ) (w : Fin n → V) (q : Equiv.Perm (Fin n)) :
    projectedPure n (w ∘ q) = projectedPure n w := by
  apply Subtype.ext
  simp only [projectedPure_apply,HilbertSymmetrization.projection_pure,
    SymmetricBinaryTapes.sym_comp]

/-- Every symmetrized pure tape is in the algebraic span of the original diagonals. -/
theorem projectedPure_mem_span_diagonal (n : ℕ) (w : Fin n → V) :
    projectedPure n w ∈ Submodule.span ℝ
      (Set.range (PAM.WienerDiagonalTensor.diagonal V n)) := by
  classical
  let M := Submodule.span ℝ (Set.range (PAM.WienerDiagonalTensor.diagonal V n))
  have hp := multilinear_polarization n (projectedPure n) w
  rw [sum_surjective_eq_sum_perm] at hp
  have hsum : (∑ q : Equiv.Perm (Fin n), projectedPure n (w ∘ q)) =
      (n.factorial : ℝ) • projectedPure n w := by
    simp only [projectedPure_perm,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  rw [hsum] at hp
  have hm : (∑ S : Finset (Fin n), (-1 : ℤ)^S.card •
      projectedPure n (fun _ ↦ ∑ i ∈ Sᶜ, w i)) ∈ M := by
    apply Submodule.sum_mem
    intro S _
    apply M.toAddSubgroup.zsmul_mem
    exact Submodule.subset_span ⟨∑ i ∈ Sᶜ, w i,(projectedPure_diagonal n _).symm⟩
  rw [← hp] at hm
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simpa only [smul_smul,inv_mul_cancel₀ hf,one_smul] using M.smul_mem (n.factorial : ℝ)⁻¹ hm

/-- Actual completion induction puts every projected tensor in the diagonal-span closure. -/
theorem projection_mem_closure_span_diagonal (n : ℕ) (x : HilbertPower V n) :
    HilbertSymmetrization.projection V n x ∈
      (Submodule.span ℝ (Set.range
        (PAM.WienerDiagonalTensor.diagonal V n))).topologicalClosure := by
  let M := Submodule.span ℝ (Set.range (PAM.WienerDiagonalTensor.diagonal V n))
  refine Completion.induction_on x
    (M.isClosed_topologicalClosure.preimage (HilbertSymmetrization.projection V n).continuous) ?_
  intro a
  have ha := mem_span_pure V n a
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w,rfl⟩ := ha
    exact M.le_topologicalClosure (projectedPure_mem_span_diagonal n w)
  | zero =>
    rw [Completion.coe_zero,map_zero]
    exact M.topologicalClosure.zero_mem
  | add a b _ _ ha hb =>
    rw [Completion.coe_add,map_add]
    exact M.topologicalClosure.add_mem ha hb
  | smul r a _ ha =>
    rw [Completion.coe_smul,map_smul]
    exact M.topologicalClosure.smul_mem r ha

/-- Original repeated diagonals span densely in every full symmetric completion. -/
theorem diagonal_span_dense (n : ℕ) : Dense
    (↑(Submodule.span ℝ (Set.range (PAM.WienerDiagonalTensor.diagonal V n))) :
      Set (SymmetricPower V n)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  intro x _
  have hx := projection_mem_closure_span_diagonal n x.val
  rwa [HilbertSymmetrization.projection_symmetric] at hx
end BCCK.DeterministicPolarization
