module

public import PAM.TensorCompletion
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise Hilbert tensors on a product measure

Finite tensors of vector-valued L² functions realize the literal pointwise
Hilbert tensor on the product space. The finite product pairing proves the
isometry before completion. No stochastic or density premise is used.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped TensorProduct

noncomputable section

namespace PAM.TensorLpProduct

variable {X Y S A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (ν : Measure X) (μ : Measure Y)
variable [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- Literal pointwise tensors of two genuine L² representatives belong to product L². -/
theorem memLp_row (h : Lp S 2 ν) (k : Lp A 2 μ) :
    MemLp (fun p : X × Y ↦
      ((h p.1 ⊗ₜ[ℝ] k p.2 : S ⊗[ℝ] A) : Completion (S ⊗[ℝ] A))) 2 (ν.prod μ) := by
  have hs : AEStronglyMeasurable (fun p : X × Y ↦
      ((h p.1 ⊗ₜ[ℝ] k p.2 : S ⊗[ℝ] A) : Completion (S ⊗[ℝ] A))) (ν.prod μ) :=
    ((Completion.continuous_coe _).comp TensorProduct.continuous_tmul).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable h).comp_fst.prodMk (Lp.aestronglyMeasurable k).comp_snd)
  apply (memLp_two_iff_integrable_sq_norm hs).mpr
  simpa only [Completion.norm_coe, TensorProduct.norm_tmul, mul_pow] using
    ((Lp.memLp h).integrable_norm_pow (by norm_num : 2 ≠ 0)).mul_prod
      ((Lp.memLp k).integrable_norm_pow (by norm_num : 2 ≠ 0))

/-- The actual pointwise tensor row in product L². -/
def row (h : Lp S 2 ν) (k : Lp A 2 μ) : Lp (Completion (S ⊗[ℝ] A)) 2 (ν.prod μ) :=
  (memLp_row ν μ h k).toLp (fun p ↦
    ((h p.1 ⊗ₜ[ℝ] k p.2 : S ⊗[ℝ] A) : Completion (S ⊗[ℝ] A)))

/-- The product realization keeps the literal pointwise Hilbert tensor. -/
theorem row_ae_eq (h : Lp S 2 ν) (k : Lp A 2 μ) :
    row ν μ h k =ᵐ[ν.prod μ] (fun p ↦
      ((h p.1 ⊗ₜ[ℝ] k p.2 : S ⊗[ℝ] A) : Completion (S ⊗[ℝ] A))) :=
  (memLp_row ν μ h k).coeFn_toLp

/-- Pointwise tensor realization is additive in its first L² factor. -/
theorem row_add_left (h h' : Lp S 2 ν) (k : Lp A 2 μ) :
    row ν μ (h + h') k = row ν μ h k + row ν μ h' k := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν μ (h + h') k, row_ae_eq ν μ h k, row_ae_eq ν μ h' k,
    Lp.coeFn_add (row ν μ h k) (row ν μ h' k),
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae_eq_comp (Lp.coeFn_add h h')]
    with p hp hh hh' ha hsum
  simp only [Function.comp_apply, Pi.add_apply] at ha hsum
  rw [hp, ha, hh, hh', hsum, TensorProduct.add_tmul, Completion.coe_add]

/-- Pointwise tensor realization is homogeneous in its first L² factor. -/
theorem row_smul_left (c : ℝ) (h : Lp S 2 ν) (k : Lp A 2 μ) :
    row ν μ (c • h) k = c • row ν μ h k := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν μ (c • h) k, row_ae_eq ν μ h k,
    Lp.coeFn_smul c (row ν μ h k),
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae_eq_comp (Lp.coeFn_smul c h)]
    with p hp hh hc hsmul
  simp only [Function.comp_apply, Pi.smul_apply] at hc hsmul
  rw [hp, hc, hh, hsmul, ← TensorProduct.smul_tmul', Completion.coe_smul]

/-- Pointwise tensor realization is additive in its second L² factor. -/
theorem row_add_right (h : Lp S 2 ν) (k k' : Lp A 2 μ) :
    row ν μ h (k + k') = row ν μ h k + row ν μ h k' := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν μ h (k + k'), row_ae_eq ν μ h k, row_ae_eq ν μ h k',
    Lp.coeFn_add (row ν μ h k) (row ν μ h k'),
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae_eq_comp (Lp.coeFn_add k k')]
    with p hp hk hk' ha hsum
  simp only [Function.comp_apply, Pi.add_apply] at ha hsum
  rw [hp, ha, hk, hk', hsum, TensorProduct.tmul_add, Completion.coe_add]

/-- Pointwise tensor realization is homogeneous in its second L² factor. -/
theorem row_smul_right (c : ℝ) (h : Lp S 2 ν) (k : Lp A 2 μ) :
    row ν μ h (c • k) = c • row ν μ h k := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν μ h (c • k), row_ae_eq ν μ h k,
    Lp.coeFn_smul c (row ν μ h k),
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae_eq_comp (Lp.coeFn_smul c k)]
    with p hp hk hc hsmul
  simp only [Function.comp_apply, Pi.smul_apply] at hc hsmul
  rw [hp, hc, hk, hsmul, TensorProduct.tmul_smul, Completion.coe_smul]

variable [SFinite ν] [SFinite μ]

/-- The actual product row pairing factors in the original Hilbert norms. -/
theorem inner_row (h h' : Lp S 2 ν) (k k' : Lp A 2 μ) :
    inner ℝ (row ν μ h k) (row ν μ h' k') = inner ℝ h h' * inner ℝ k k' := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ p : X × Y, inner ℝ (h p.1) (h' p.1) * inner ℝ (k p.2) (k' p.2) ∂ν.prod μ := by
      apply integral_congr_ae
      filter_upwards [row_ae_eq ν μ h k, row_ae_eq ν μ h' k'] with p hp hq
      rw [hp, hq, Completion.inner_coe, TensorProduct.inner_tmul]
    _ = _ := integral_prod_mul (fun x ↦ inner ℝ (h x) (h' x)) (fun y ↦ inner ℝ (k y) (k' y))

/-- Actual finite product realization of vector-valued L² tensors. -/
def raw : (Lp S 2 ν ⊗[ℝ] Lp A 2 μ) →ₗ[ℝ] Lp (Completion (S ⊗[ℝ] A)) 2 (ν.prod μ) :=
  TensorProduct.lift
    { toFun := fun h ↦
        { toFun := row ν μ h
          map_add' := row_add_right ν μ h
          map_smul' := fun c k ↦ row_smul_right ν μ c h k }
      map_add' := fun h h' ↦ by
        apply LinearMap.ext
        intro k
        exact row_add_left ν μ h h' k
      map_smul' := fun c h ↦ by
        apply LinearMap.ext
        intro k
        exact row_smul_left ν μ c h k }

omit [SFinite ν] [SFinite μ] in
/-- Finite pure tensors retain their literal product row. -/
theorem raw_tmul (h : Lp S 2 ν) (k : Lp A 2 μ) : raw ν μ (h ⊗ₜ[ℝ] k) = row ν μ h k := rfl

/-- Full finite Gram identity, including arbitrary finite tensor cancellations. -/
theorem inner_raw (u v : Lp S 2 ν ⊗[ℝ] Lp A 2 μ) :
    inner ℝ (raw ν μ u) (raw ν μ v) = inner ℝ u v := by
  induction u using TensorProduct.inductionOn with
  | tmul h k =>
    induction v using TensorProduct.inductionOn with
    | tmul h' k' => exact inner_row ν μ h h' k k'
    | add v w hv hw => simp only [map_add, inner_add_right, hv, hw]
  | add u v hu hv => simp only [map_add, inner_add_left, hu, hv]

/-- The finite vector-valued L² product realization is genuinely isometric. -/
def rawIsometry : (Lp S 2 ν ⊗[ℝ] Lp A 2 μ) →ₗᵢ[ℝ]
    Lp (Completion (S ⊗[ℝ] A)) 2 (ν.prod μ) where
  toLinearMap := raw ν μ
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_raw]

/-- Completed pointwise product realization, with no assumed density or isometry. -/
def realize : Completion (Lp S 2 ν ⊗[ℝ] Lp A 2 μ) →ₗᵢ[ℝ]
    Lp (Completion (S ⊗[ℝ] A)) 2 (ν.prod μ) :=
  (rawIsometry ν μ).fromCompletion

/-- The completed product realization agrees with every original finite pure tensor. -/
theorem realize_tmul (h : Lp S 2 ν) (k : Lp A 2 μ) :
    realize ν μ ((h ⊗ₜ[ℝ] k : Lp S 2 ν ⊗[ℝ] Lp A 2 μ) :
      Completion (Lp S 2 ν ⊗[ℝ] Lp A 2 μ)) = row ν μ h k := by
  rw [realize, LinearIsometry.fromCompletion_apply_coe]
  rfl

/-- Literal pointwise pure-tensor representative after completion. -/
theorem realize_tmul_ae_eq (h : Lp S 2 ν) (k : Lp A 2 μ) :
    realize ν μ ((h ⊗ₜ[ℝ] k : Lp S 2 ν ⊗[ℝ] Lp A 2 μ) :
      Completion (Lp S 2 ν ⊗[ℝ] Lp A 2 μ)) =ᵐ[ν.prod μ]
        (fun p ↦ ((h p.1 ⊗ₜ[ℝ] k p.2 : S ⊗[ℝ] A) : Completion (S ⊗[ℝ] A))) := by
  rw [realize_tmul]
  exact row_ae_eq ν μ h k

end PAM.TensorLpProduct
