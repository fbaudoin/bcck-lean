module

public import PAM.OrderedWienerSymmetric

/-! # Exact transport of Hilbert tensor powers and their symmetric subspaces

Actual tensor-product isometries extend to the original tensor completions.
Pure tensors, slot permutations and the literal factorial average are retained.
An onto Hilbert isometry gives onto transport of the full symmetric powers,
including the genuine scalar order zero. No stochastic map is postulated.
-/

@[expose] public section
open UniformSpace
open scoped TensorProduct
noncomputable section
namespace BCCK.HilbertTensorTransport
open PAM.OrderedWienerTensor
universe u
variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The actual algebraic tensor-power isometry, with identity scalar order zero. -/
def powerMap (J : E →ₗᵢ[ℝ] F) : (n : ℕ) → Power E n →ₗᵢ[ℝ] Power F n
  | 0 => LinearIsometry.id
  | n + 1 => TensorProduct.mapIsometry J (powerMap J n)

/-- Every original algebraic pure tensor keeps its literal slotwise values. -/
theorem powerMap_pure (J : E →ₗᵢ[ℝ] F) {n : ℕ} (h : Fin n → E) :
    powerMap J n (pure E h) = pure F (fun i ↦ J (h i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.mapIsometry J (powerMap J n)
      (h 0 ⊗ₜ[ℝ] pure E (fun i : Fin n ↦ h i.succ)) = _
    rw [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
    change J (h 0) ⊗ₜ[ℝ] (powerMap J n) (pure E (fun i : Fin n ↦ h i.succ)) =
      J (h 0) ⊗ₜ[ℝ] pure F (fun i : Fin n ↦ J (h i.succ))
    rw [ih]

/-- The actual isometric map of the original completed tensor powers. -/
def completedMap (J : E →ₗᵢ[ℝ] F) (n : ℕ) : HilbertPower E n →ₗᵢ[ℝ] HilbertPower F n :=
  (powerMap J n).completion

/-- The completed map retains every original pure tensor. -/
theorem completedMap_pure (J : E →ₗᵢ[ℝ] F) {n : ℕ} (h : Fin n → E) :
    completedMap J n (pureHilbert E h) = pureHilbert F (fun i ↦ J (h i)) := by
  rw [completedMap, pureHilbert, LinearIsometry.completion_apply_coe, powerMap_pure]
  rfl

/-- Slot permutation commutes with actual completed transport. -/
theorem completedMap_permute (J : E →ₗᵢ[ℝ] F) {n : ℕ} (p : Equiv.Perm (Fin n))
    (x : HilbertPower E n) :
    completedMap J n (permute E p x) = permute F p (completedMap J n x) := by
  have he := continuousLinearMap_ext_pure E
    ((completedMap J n).toContinuousLinearMap.comp (permute E p).toContinuousLinearMap)
    ((permute F p).toContinuousLinearMap.comp (completedMap J n).toContinuousLinearMap)
    (fun h ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        permute_pureHilbert, completedMap_pure]
      rfl)
  exact congrArg (fun L ↦ L x) he

/-- The literal 1/n! symmetrized pure tensor retains its normalization. -/
theorem completedMap_sym (J : E →ₗᵢ[ℝ] F) {n : ℕ} (h : Fin n → E) :
    completedMap J n (sym E h) = sym F (fun i ↦ J (h i)) := by
  simp only [sym, map_smul, map_sum, completedMap_pure]
  rfl

/-- Actual transport restricted to the full permutation-fixed symmetric subspace. -/
def symmetricMap (J : E →ₗᵢ[ℝ] F) (n : ℕ) : SymmetricPower E n →ₗᵢ[ℝ] SymmetricPower F n where
  toFun x := ⟨completedMap J n x, fun p ↦ by
    rw [← completedMap_permute, x.property p]⟩
  map_add' x y := Subtype.ext ((completedMap J n).map_add x y)
  map_smul' c x := Subtype.ext ((completedMap J n).map_smul c x)
  norm_map' x := (completedMap J n).norm_map x

/-- The full factorial-normalized averaging operator commutes with transport. -/
theorem completedMap_average (J : E →ₗᵢ[ℝ] F) (n : ℕ) (x : HilbertPower E n) :
    completedMap J n (average E n x) = average F n (completedMap J n x) := by
  classical
  simp only [average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun p _ ↦ completedMap_permute J p x)

/-- Inverse original Hilbert isometries genuinely recover every completed tensor. -/
theorem completedMap_inverse (J : E ≃ₗᵢ[ℝ] F) (n : ℕ) (x : HilbertPower E n) :
    completedMap J.symm.toLinearIsometry n (completedMap J.toLinearIsometry n x) = x := by
  have he := continuousLinearMap_ext_pure E
    ((completedMap J.symm.toLinearIsometry n).toContinuousLinearMap.comp
      (completedMap J.toLinearIsometry n).toContinuousLinearMap)
    (ContinuousLinearMap.id ℝ _) (fun h ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        completedMap_pure, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.id_apply])
  exact congrArg (fun L ↦ L x) he

/-- Onto correspondence of the original completed tensor powers. -/
def completedEquivalence (J : E ≃ₗᵢ[ℝ] F) (n : ℕ) : HilbertPower E n ≃ₗᵢ[ℝ] HilbertPower F n :=
  LinearIsometryEquiv.ofSurjective (completedMap J.toLinearIsometry n) (fun y ↦
    ⟨completedMap J.symm.toLinearIsometry n y,
      by simpa only [LinearIsometryEquiv.symm_symm] using completedMap_inverse J.symm n y⟩)

/-- Onto correspondence of the entire original symmetric Hilbert powers. -/
def symmetricEquivalence (J : E ≃ₗᵢ[ℝ] F) (n : ℕ) :
    SymmetricPower E n ≃ₗᵢ[ℝ] SymmetricPower F n :=
  LinearIsometryEquiv.ofSurjective (symmetricMap J.toLinearIsometry n) (fun y ↦
    ⟨symmetricMap J.symm.toLinearIsometry n y, Subtype.ext (by
      change completedMap J.toLinearIsometry n
        (completedMap J.symm.toLinearIsometry n y.val) = y.val
      simpa only [LinearIsometryEquiv.symm_symm] using completedMap_inverse J.symm n y.val)⟩)

/-- The onto symmetric correspondence preserves literal symmetrized pure tensors. -/
theorem symmetricEquivalence_sym (J : E ≃ₗᵢ[ℝ] F) {n : ℕ} (h : Fin n → E) :
    symmetricEquivalence J n ⟨sym E h, sym_mem E h⟩ =
      ⟨sym F (fun i ↦ J (h i)), sym_mem F _⟩ :=
  Subtype.ext (completedMap_sym J.toLinearIsometry h)

/-- Order-zero scalar multiples of the genuine unit tensor are unchanged. -/
theorem completedMap_scalar (J : E →ₗᵢ[ℝ] F) (c : ℝ) :
    completedMap J 0 (c • pureHilbert E (Fin.elim0 : Fin 0 → E)) =
      c • pureHilbert F (Fin.elim0 : Fin 0 → F) := by
  rw [map_smul, completedMap_pure]
  rfl

/-- The onto completed correspondence uses the actual constructed forward map. -/
theorem completedEquivalence_apply (J : E ≃ₗᵢ[ℝ] F) (n : ℕ) (x : HilbertPower E n) :
    completedEquivalence J n x = completedMap J.toLinearIsometry n x := rfl

/-- The onto symmetric correspondence retains its actual completed forward value. -/
theorem symmetricEquivalence_apply_val (J : E ≃ₗᵢ[ℝ] F) (n : ℕ) (x : SymmetricPower E n) :
    (symmetricEquivalence J n x).val = completedMap J.toLinearIsometry n x.val := rfl
end BCCK.HilbertTensorTransport
