module
public import BCCK.WienerDivergenceRows

/-! # Actual vector-valued noise L² and its scalar tensor realization

The original sub-sigma algebra is retained through its genuine trimmed measure.
The actual scalar/vector tensor realization is onto the corresponding original
noise-measurable vector space, without a separability assumption.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.NoiseVectorTensor

section Tensor
variable {E F A B : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- The genuine completed tensor map preserves inverse Hilbert isometries. -/
theorem map_inverse (J : E ≃ₗᵢ[ℝ] F) (K : A ≃ₗᵢ[ℝ] B)
    (c : Completion (E ⊗[ℝ] A)) :
    PAM.CompletedTensorMap.map J.symm.toLinearIsometry K.symm.toLinearIsometry
      (PAM.CompletedTensorMap.map J.toLinearIsometry K.toLinearIsometry c) = c := by
  refine Completion.induction_on c
    (isClosed_eq ((PAM.CompletedTensorMap.map J.symm.toLinearIsometry
      K.symm.toLinearIsometry).continuous.comp
        (PAM.CompletedTensorMap.map J.toLinearIsometry K.toLinearIsometry).continuous)
      continuous_id) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul e a => simp only [PAM.CompletedTensorMap.map_tmul,
      LinearIsometryEquiv.coe_toLinearIsometry, J.symm_apply_apply, K.symm_apply_apply]
  | add x y hx hy => simp only [Completion.coe_add, map_add, hx, hy]

/-- Actual completed tensor equivalence, derived from the original factor equivalences. -/
def tensorEquivalence (J : E ≃ₗᵢ[ℝ] F) (K : A ≃ₗᵢ[ℝ] B) :
    Completion (E ⊗[ℝ] A) ≃ₗᵢ[ℝ] Completion (F ⊗[ℝ] B) :=
  { PAM.CompletedTensorMap.map J.toLinearIsometry K.toLinearIsometry with
    invFun := PAM.CompletedTensorMap.map J.symm.toLinearIsometry K.symm.toLinearIsometry
    left_inv := map_inverse J K
    right_inv := map_inverse J.symm K.symm }
end Tensor

variable {Ω V : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (P : Measure Ω) (hm : m ≤ mΩ)

/-- Original scalar and vector noise L² retain exactly the given sub-sigma algebra. -/
def equivalence : Completion (V ⊗[ℝ] lpMeas ℝ ℝ m 2 P) ≃ₗᵢ[ℝ] lpMeas V ℝ m 2 P :=
  ((tensorEquivalence (LinearIsometryEquiv.refl ℝ V)
    (lpMeasToLpTrimLie ℝ ℝ 2 P hm)).trans
      (@PAM.ScalarTensorLp.equivalence Ω V m (P.trim hm) _ _ _)).trans
        (lpMeasToLpTrimLie V ℝ 2 P hm).symm

/-- Every original scalar-noise pure row keeps its actual original random representative. -/
theorem equivalence_tmul_ae (v : V) (r : lpMeas ℝ ℝ m 2 P) :
    ((equivalence m P hm
      ((v ⊗ₜ[ℝ] r : V ⊗[ℝ] lpMeas ℝ ℝ m 2 P) :
        Completion (V ⊗[ℝ] lpMeas ℝ ℝ m 2 P))).val : Ω → V)
      =ᵐ[P] (fun ω ↦ r.val ω • v) := by
  let s := lpMeasToLpTrimLie ℝ ℝ 2 P hm r
  have hrow := @PAM.ScalarTensorLp.row_ae_eq Ω V m (P.trim hm) _ _ v s
  have hs : s =ᵐ[P] r.val := lpMeasToLpTrim_ae_eq hm r
  have ht := ae_eq_of_ae_eq_trim hrow
  have hout := lpTrimToLpMeas_ae_eq (𝕜 := ℝ) hm
    (@PAM.ScalarTensorLp.row Ω V m (P.trim hm) _ _ v s)
  have he : equivalence m P hm
      ((v ⊗ₜ[ℝ] r : V ⊗[ℝ] lpMeas ℝ ℝ m 2 P) :
        Completion (V ⊗[ℝ] lpMeas ℝ ℝ m 2 P)) =
      (lpMeasToLpTrimLie V ℝ 2 P hm).symm (@PAM.ScalarTensorLp.row Ω V m (P.trim hm) _ _ v s) := by
    change (lpMeasToLpTrimLie V ℝ 2 P hm).symm
      (@PAM.ScalarTensorLp.realize Ω V m (P.trim hm) _ _ _
        (PAM.CompletedTensorMap.map (LinearIsometry.id)
          (lpMeasToLpTrimLie ℝ ℝ 2 P hm).toLinearIsometry _)) = _
    rw [PAM.CompletedTensorMap.map_tmul]
    rw [@PAM.ScalarTensorLp.realize_tmul Ω V m (P.trim hm) _ _ _]
    rfl
  rw [he]
  filter_upwards [hout, ht, hs] with ω ho ht hs
  exact ho.trans (ht.trans (congrArg (fun a : ℝ ↦ a • v) hs))

/-- The actual realization in the unchanged ambient vector L² space. -/
def ambient : Completion (V ⊗[ℝ] lpMeas ℝ ℝ m 2 P) →ₗᵢ[ℝ] Lp V 2 P :=
  (lpMeas V ℝ m 2 P).subtypeₗᵢ.comp (equivalence m P hm).toLinearIsometry

/-- Original scalar-noise pure rows realize the actual unchanged ambient scalar/vector row. -/
theorem ambient_tmul (v : V) (r : lpMeas ℝ ℝ m 2 P) :
    ambient m P hm ((v ⊗ₜ[ℝ] r : V ⊗[ℝ] lpMeas ℝ ℝ m 2 P) :
      Completion (V ⊗[ℝ] lpMeas ℝ ℝ m 2 P)) = PAM.ScalarTensorLp.row P v r.val := by
  apply Lp.ext
  exact (equivalence_tmul_ae m P hm v r).trans (PAM.ScalarTensorLp.row_ae_eq P v r.val).symm

/-- The original-noise realization is onto exactly the genuine noise-measurable vector subspace. -/
theorem range_ambient : (ambient (V := V) m P hm).toLinearMap.range = lpMeas V ℝ m 2 P := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact (equivalence m P hm c).property
  · intro f hf
    obtain ⟨c, hc⟩ := (equivalence (V := V) m P hm).surjective ⟨f, hf⟩
    exact ⟨c, congrArg Subtype.val hc⟩

end BCCK.NoiseVectorTensor
