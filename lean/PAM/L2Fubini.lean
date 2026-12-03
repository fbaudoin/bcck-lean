module

public import PAM.ScalarTensorLp
public import PAM.PredictableLpDensity
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual L² time/product Fubini equivalence

Finite scalar-time/random-vector rows realize the original product-measure
functions. Their exact pairing yields a completed isometry. For nonnegative
Lebesgue time and a finite sample measure, full product rectangle density makes
this isometry onto, without a separability assumption on the Hilbert target.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct NNReal ENNReal

noncomputable section

namespace PAM.L2Fubini

variable {X Ω E : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable (ν : Measure X) (μ : Measure Ω)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual scalar-time/random-vector products have genuine product L² membership. -/
theorem memLp_row (r : Lp E 2 μ) (h : Lp ℝ 2 ν) :
    MemLp (fun p : X × Ω ↦ h p.1 • r p.2) 2 (ν.prod μ) := by
  have hs : AEStronglyMeasurable (fun p : X × Ω ↦ h p.1 • r p.2) (ν.prod μ) :=
    (Lp.aestronglyMeasurable h).comp_fst.smul (Lp.aestronglyMeasurable r).comp_snd
  apply (memLp_two_iff_integrable_sq_norm hs).mpr
  simpa only [norm_smul, mul_pow] using
    ((Lp.memLp h).integrable_norm_pow (by norm_num : 2 ≠ 0)).mul_prod
      ((Lp.memLp r).integrable_norm_pow (by norm_num : 2 ≠ 0))

/-- The literal scalar-time/random-vector row in product L². -/
def row (r : Lp E 2 μ) (h : Lp ℝ 2 ν) : Lp E 2 (ν.prod μ) :=
  (memLp_row ν μ r h).toLp (fun p ↦ h p.1 • r p.2)

/-- The product L² representative agrees with the literal row. -/
theorem row_ae_eq (r : Lp E 2 μ) (h : Lp ℝ 2 ν) :
    row ν μ r h =ᵐ[ν.prod μ] (fun p ↦ h p.1 • r p.2) :=
  (memLp_row ν μ r h).coeFn_toLp

/-- Product rows are additive in the random-vector slot. -/
theorem row_add_left (r s : Lp E 2 μ) (h : Lp ℝ 2 ν) :
    row ν μ (r + s) h = row ν μ r h + row ν μ s h := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν μ (r + s) h, row_ae_eq ν μ r h, row_ae_eq ν μ s h,
    Lp.coeFn_add (row ν μ r h) (row ν μ s h),
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae_eq_comp (Lp.coeFn_add r s)]
    with p hp hr hs ha hsum
  simp only [Function.comp_apply, Pi.add_apply] at ha hsum
  rw [hp, ha, hr, hs, hsum, smul_add]

/-- Product rows are homogeneous in the random-vector slot. -/
theorem row_smul_left (c : ℝ) (r : Lp E 2 μ) (h : Lp ℝ 2 ν) :
    row ν μ (c • r) h = c • row ν μ r h := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν μ (c • r) h, row_ae_eq ν μ r h,
    Lp.coeFn_smul c (row ν μ r h),
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae_eq_comp (Lp.coeFn_smul c r)]
    with p hp hr hc hsmul
  simp only [Function.comp_apply, Pi.smul_apply] at hc hsmul
  rw [hp, hc, hr, hsmul, smul_smul, smul_smul, mul_comm]

/-- Product rows are additive in the scalar-time slot. -/
theorem row_add_right (r : Lp E 2 μ) (h k : Lp ℝ 2 ν) :
    row ν μ r (h + k) = row ν μ r h + row ν μ r k := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν μ r (h + k), row_ae_eq ν μ r h, row_ae_eq ν μ r k,
    Lp.coeFn_add (row ν μ r h) (row ν μ r k),
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae_eq_comp (Lp.coeFn_add h k)]
    with p hp hh hk ha hsum
  simp only [Function.comp_apply, Pi.add_apply] at ha hsum
  rw [hp, ha, hh, hk, hsum, add_smul]

/-- Product rows are homogeneous in the scalar-time slot. -/
theorem row_smul_right (c : ℝ) (r : Lp E 2 μ) (h : Lp ℝ 2 ν) :
    row ν μ r (c • h) = c • row ν μ r h := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν μ r (c • h), row_ae_eq ν μ r h,
    Lp.coeFn_smul c (row ν μ r h),
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae_eq_comp (Lp.coeFn_smul c h)]
    with p hp hr hc hsmul
  simp only [Function.comp_apply, Pi.smul_apply] at hc hsmul
  rw [hp, hc, hr, hsmul, smul_smul]
  rfl

variable [SFinite ν] [SFinite μ]

/-- The product row pairing is exactly the original Hilbert tensor pairing. -/
theorem inner_row (r s : Lp E 2 μ) (h k : Lp ℝ 2 ν) :
    inner ℝ (row ν μ r h) (row ν μ s k) = inner ℝ r s * inner ℝ h k := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ p : X × Ω, inner ℝ (h p.1) (k p.1) * inner ℝ (r p.2) (s p.2) ∂ν.prod μ := by
      apply integral_congr_ae
      filter_upwards [row_ae_eq ν μ r h, row_ae_eq ν μ s k] with p hp hq
      rw [hp, hq]
      simp only [real_inner_smul_left, real_inner_smul_right, Real.inner_apply]
      ring
    _ = _ := (integral_prod_mul (μ := ν) (ν := μ)
      (fun x ↦ inner ℝ (h x) (k x)) (fun ω ↦ inner ℝ (r ω) (s ω))).trans (mul_comm _ _)

/-- The original finite scalar/random-vector tensor realization. -/
def raw : (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν) →ₗ[ℝ] Lp E 2 (ν.prod μ) :=
  TensorProduct.lift
    { toFun := fun r ↦
        { toFun := row ν μ r
          map_add' := row_add_right ν μ r
          map_smul' := fun c h ↦ row_smul_right ν μ c r h }
      map_add' := fun r s ↦ by
        apply LinearMap.ext
        intro h
        exact row_add_left ν μ r s h
      map_smul' := fun c r ↦ by
        apply LinearMap.ext
        intro h
        exact row_smul_left ν μ c r h }

omit [SFinite ν] [SFinite μ] in
/-- The finite tensor realization agrees with literal product rows. -/
theorem raw_tmul (r : Lp E 2 μ) (h : Lp ℝ 2 ν) : raw ν μ (r ⊗ₜ[ℝ] h) = row ν μ r h := rfl

/-- Exact finite-tensor pairing before completion. -/
theorem inner_raw (u v : Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν) :
    inner ℝ (raw ν μ u) (raw ν μ v) = inner ℝ u v := by
  induction u using TensorProduct.inductionOn with
  | tmul r h =>
    induction v using TensorProduct.inductionOn with
    | tmul s k => exact inner_row ν μ r s h k
    | add v w hv hw => simp only [map_add, inner_add_right, hv, hw]
  | add u v hu hv => simp only [map_add, inner_add_left, hu, hv]

/-- Finite product realization is an isometry in the unchanged tensor norm. -/
def rawIsometry : (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν) →ₗᵢ[ℝ] Lp E 2 (ν.prod μ) where
  toLinearMap := raw ν μ
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_raw]

variable [CompleteSpace E]

/-- The actual product realization on Hilbert tensor completion. -/
def realize : Completion (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν) →ₗᵢ[ℝ] Lp E 2 (ν.prod μ) :=
  (rawIsometry ν μ).fromCompletion

/-- Completed realization retains each literal row. -/
theorem realize_tmul (r : Lp E 2 μ) (h : Lp ℝ 2 ν) :
    realize ν μ ((r ⊗ₜ[ℝ] h : Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν) :
      Completion (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν)) = row ν μ r h := by
  rw [realize, LinearIsometry.fromCompletion_apply_coe]
  rfl

/-- The actual product realization has closed range. -/
theorem isClosed_range_realize : IsClosed (Set.range (realize (E := E) ν μ)) :=
  (realize ν μ).isometry.isUniformInducing.isComplete_range.isClosed

/-- The actual isometric uncurry map from iterated L² to product L². -/
def uncurry : Lp (Lp E 2 μ) 2 ν →ₗᵢ[ℝ] Lp E 2 (ν.prod μ) :=
  (realize (E := E) ν μ).comp
    (ScalarTensorLp.equivalence (S := Lp E 2 μ) ν).symm.toLinearIsometry

set_option maxHeartbeats 800000 in
/-- Uncurrying a genuine scalar-time/random-vector row retains its actual representative. -/
theorem uncurry_row (r : Lp E 2 μ) (h : Lp ℝ 2 ν) :
    uncurry (E := E) ν μ (ScalarTensorLp.row (S := Lp E 2 μ) ν r h) = row ν μ r h := by
  have he : ScalarTensorLp.equivalence (S := Lp E 2 μ) ν
      (((r ⊗ₜ[ℝ] h : Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν)) :
        Completion (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν)) = ScalarTensorLp.row ν r h :=
    ScalarTensorLp.realize_tmul ν r h
  have hinv : (ScalarTensorLp.equivalence (S := Lp E 2 μ) ν).symm
      (ScalarTensorLp.row ν r h) =
      (((r ⊗ₜ[ℝ] h : Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν)) :
        Completion (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 ν)) := by
    apply (ScalarTensorLp.equivalence (S := Lp E 2 μ) ν).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact he.symm
  change realize (E := E) ν μ
    ((ScalarTensorLp.equivalence (S := Lp E 2 μ) ν).symm (ScalarTensorLp.row ν r h)) = _
  rw [hinv]
  exact realize_tmul ν μ r h

end PAM.L2Fubini
