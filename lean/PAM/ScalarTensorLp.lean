module

public import PAM.TensorLpSurjective

/-!
# Scalar random rows and spatial Hilbert tensors

The actual finite map sends `v ⊗ r` to the vector-valued L² class with
representative `r(ω) • v`. Its product pairing is proved before completion.
Indicator density gives surjectivity onto the genuine vector-valued L² space,
without separability, countability or a stochastic-isometry premise.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct ENNReal

noncomputable section

namespace PAM.ScalarTensorLp

variable {X S : Type*} [MeasurableSpace X] (ν : Measure X)
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- An actual scalar L² row times a fixed spatial Hilbert vector. -/
def row : S →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp S 2 ν :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.compLpL₂ 2 ν

/-- The row has exactly the original scalar-times-vector representative. -/
theorem row_ae_eq (v : S) (r : Lp ℝ 2 ν) :
    row ν v r =ᵐ[ν] (fun x ↦ r x • v) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).flip v).coeFn_compLp r

/-- Exact scalar/spatial product pairing, with no bounded-random-coefficient premise. -/
theorem inner_row (v w : S) (r s : Lp ℝ 2 ν) :
    inner ℝ (row ν v r) (row ν w s) = inner ℝ v w * inner ℝ r s := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, inner ℝ (r x) (s x) * inner ℝ v w ∂ν := by
      apply integral_congr_ae
      filter_upwards [row_ae_eq ν v r, row_ae_eq ν w s] with x hx hy
      rw [hx, hy]
      simp only [real_inner_smul_left, real_inner_smul_right, Real.inner_apply]
      ring
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- The actual scalar/spatial realization before deterministic tensor completion. -/
def raw : (S ⊗[ℝ] Lp ℝ 2 ν) →ₗ[ℝ] Lp S 2 ν :=
  TensorProduct.lift (row ν).toLinearMap₁₂

/-- Finite pure tensors realize the original scalar-times-spatial row. -/
theorem raw_tmul (v : S) (r : Lp ℝ 2 ν) : raw ν (v ⊗ₜ[ℝ] r) = row ν v r := rfl

/-- All finite tensors preserve the actual product pairing, including null cancellations. -/
theorem inner_raw (u v : S ⊗[ℝ] Lp ℝ 2 ν) :
    inner ℝ (raw ν u) (raw ν v) = inner ℝ u v := by
  induction u using TensorProduct.inductionOn with
  | tmul a r =>
    induction v using TensorProduct.inductionOn with
    | tmul b s => exact inner_row ν a b r s
    | add v w hv hw => simp only [map_add, inner_add_right, hv, hw]
  | add u v hu hv => simp only [map_add, inner_add_left, hu, hv]

/-- The finite scalar/spatial realization is an actual isometry. -/
def rawIsometry : (S ⊗[ℝ] Lp ℝ 2 ν) →ₗᵢ[ℝ] Lp S 2 ν where
  toLinearMap := raw ν
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_raw]

variable [CompleteSpace S]

/-- Scalar/spatial realization on the actual Hilbert tensor completion. -/
def realize : Completion (S ⊗[ℝ] Lp ℝ 2 ν) →ₗᵢ[ℝ] Lp S 2 ν :=
  (rawIsometry ν).fromCompletion

/-- The completed realization agrees with every literal scalar-times-vector row. -/
theorem realize_tmul (v : S) (r : Lp ℝ 2 ν) :
    realize ν ((v ⊗ₜ[ℝ] r : S ⊗[ℝ] Lp ℝ 2 ν) : Completion (S ⊗[ℝ] Lp ℝ 2 ν)) =
      row ν v r := by
  rw [realize, LinearIsometry.fromCompletion_apply_coe]
  rfl

/-- The completed realization retains its actual pointwise row representative. -/
theorem realize_tmul_ae_eq (v : S) (r : Lp ℝ 2 ν) :
    realize ν ((v ⊗ₜ[ℝ] r : S ⊗[ℝ] Lp ℝ 2 ν) : Completion (S ⊗[ℝ] Lp ℝ 2 ν))
      =ᵐ[ν] (fun x ↦ r x • v) := by
  rw [realize_tmul]
  exact row_ae_eq ν v r

omit [CompleteSpace S] in
/-- Every finite-measure vector-valued indicator is an actual scalar/spatial tensor row. -/
theorem row_indicator {s : Set X} (hs : MeasurableSet s) (hfin : ν s ≠ ∞) (v : S) :
    row ν v (indicatorConstLp 2 hs hfin (1 : ℝ)) = indicatorConstLp 2 hs hfin v := by
  apply Lp.ext
  filter_upwards [row_ae_eq ν v (indicatorConstLp 2 hs hfin (1 : ℝ)),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hfin) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hfin) (c := v)] with x hx h1 hv
  rw [hx, h1, hv]
  by_cases h : x ∈ s <;> simp [h]

/-- The actual completed scalar/spatial image is closed. -/
theorem isClosed_range_realize : IsClosed (Set.range (realize (S := S) ν)) :=
  (realize ν).isometry.isUniformInducing.isComplete_range.isClosed

/-- The scalar/spatial realization is onto actual vector-valued L², proved by
ordinary indicator induction without separability or countability assumptions. -/
theorem surjective_realize : Function.Surjective (realize (S := S) ν) := by
  let R := LinearMap.range (realize (S := S) ν).toLinearMap
  have hR : IsClosed (R : Set (Lp S 2 ν)) := isClosed_range_realize ν
  intro f
  change f ∈ R
  refine Lp.induction (by norm_num) (fun g ↦ g ∈ R) ?_
    (fun _ _ _ _ _ hf hg ↦ R.add_mem hf hg) hR f
  intro v s hs hfin
  refine ⟨((v ⊗ₜ[ℝ] indicatorConstLp 2 hs hfin.ne (1 : ℝ) :
    S ⊗[ℝ] Lp ℝ 2 ν) : Completion (S ⊗[ℝ] Lp ℝ 2 ν)), ?_⟩
  rw [LinearIsometry.coe_toLinearMap, realize_tmul, row_indicator]
  simp only [Lp.simpleFunc.coe_indicatorConst]

/-- Actual scalar/spatial Hilbert tensor–L² equivalence, with the original norms. -/
def equivalence : Completion (S ⊗[ℝ] Lp ℝ 2 ν) ≃ₗᵢ[ℝ] Lp S 2 ν :=
  LinearIsometryEquiv.ofSurjective (realize ν) (surjective_realize ν)

end PAM.ScalarTensorLp
