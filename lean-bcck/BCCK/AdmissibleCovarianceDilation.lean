module
public import BCCK.AdmissiblePotential
public import BCCK.SobolevCompletion

/-! # Spatial dilation of the literal full covariance test class -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.AdmissibleCovarianceDilation
variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) (S : X ≃ᵐ X) (b : ℝ≥0∞)
  (hm : μ = b • μ.map S)
  (K : X → X → ℝ≥0∞) (hK : Measurable (Function.uncurry K))
  (c : ℝ≥0∞) (hscale : ∀ x y, K (S x) (S y) = c*K x y)

include hm in
/-- Actual spatial change of variables, including infinite nonnegative integrals. -/
theorem lintegral_dilated (F : X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂μ) = b * ∫⁻ x, F (S x) ∂μ := by
  calc
    _ = ∫⁻ x, F x ∂(b • μ.map S) := congrArg (lintegral · F) hm
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF S.measurable]

include hm hK hscale in
/-- The full absolute test potential has the exact spatial and kernel factors. -/
theorem absolutePotential (f : X → ℝ) (hf : Measurable f) (x : X) :
    AdmissibleTests.absolutePotential μ K (f ∘ S.symm) (S x) =
      (b*c)*AdmissibleTests.absolutePotential μ K f x := by
  have hF : Measurable (fun y ↦ K (S x) y * ENNReal.ofReal |f (S.symm y)|) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_norm.comp (hf.comp S.symm.measurable)).ennreal_ofReal)
  simp only [AdmissibleTests.absolutePotential, Function.comp_apply]
  rw [lintegral_dilated μ S b hm _ hF, mul_assoc]
  congr 1
  have hF' : Measurable (fun y ↦ K x y * ENNReal.ofReal |f y|) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_norm.comp hf).ennreal_ofReal
  rw [← lintegral_const_mul _ hF']
  apply lintegral_congr
  intro y
  simp only [MeasurableEquiv.symm_apply_apply, hscale, mul_assoc]

include hm hK hscale in
/-- The actual signed potential obeys the same change of variables. -/
theorem potential (f : X → ℝ) (hf : Measurable f) (x : X) :
    AdmissiblePotential.potential μ K ((f : X → ℝ) ∘ S.symm) (S x) =
      (b*c).toReal * AdmissiblePotential.potential μ K f x := by
  let F := fun y ↦ (K (S x) y).toReal * f (S.symm y)
  have hF : Measurable F :=
    ((hK.comp (measurable_const.prodMk measurable_id)).ennreal_toReal).mul
      (hf.comp S.symm.measurable)
  change (∫ y, F y ∂μ) = _
  calc
    _ = ∫ y, F y ∂(b • μ.map S) := congrArg (fun m ↦ ∫ y, F y ∂m) hm
    _ = b.toReal * ∫ y, F (S y) ∂μ := by
      rw [integral_smul_measure, smul_eq_mul,
        integral_map S.measurable.aemeasurable hF.aestronglyMeasurable]
    _ = _ := by
      have h (y : X) : F (S y) = c.toReal*((K x y).toReal*f y) := by
        simp only [F, MeasurableEquiv.symm_apply_apply, hscale, ENNReal.toReal_mul, mul_assoc]
      simp_rw [h]
      rw [integral_const_mul, ENNReal.toReal_mul, mul_assoc]
      rfl

variable [SFinite μ]

include hm hK hscale in
/-- Genuine nonnegative full test energy scales without imposing a finite covariance diagonal. -/
theorem energy (f : X → ℝ) (hf : Measurable f) :
    AdmissibleTests.energy μ K (f ∘ S.symm) =
      (b*(b*c)^2)*AdmissibleTests.energy μ K f := by
  have hg := hf.comp S.symm.measurable
  rw [AdmissibleTests.energy_eq_square μ hK hg, AdmissibleTests.energy_eq_square μ hK hf]
  rw [lintegral_dilated μ S b hm _
    ((AdmissibleTests.measurable_absolutePotential μ hK hg).pow_const 2)]
  simp_rw [absolutePotential μ S b hm K hK c hscale f hf, mul_pow]
  rw [lintegral_const_mul _ ((AdmissibleTests.measurable_absolutePotential μ hK hf).pow_const 2),
    ← mul_assoc]

include hm hK hscale in
/-- Finite full tests stay admissible under the actual spatial dilation. -/
theorem admissible (hb : b < ∞) (hc : c < ∞) (f : X → ℝ)
    (hf : AdmissibleTests.Admissible μ K f) :
    AdmissibleTests.Admissible μ K (f ∘ S.symm) := by
  refine ⟨hf.1.comp S.symm.measurable,?_⟩
  rw [energy μ S b hm K hK c hscale f hf.1]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hb
    (ENNReal.pow_lt_top (ENNReal.mul_lt_top hb hc))) hf.2

variable (hb : b < ∞) (hc : c < ∞)

local notation "Test" => AdmissibleTests.space μ hK
local notation "J" => AdmissiblePotential.transform μ hK

/-- The actual linear map on the original full signed test space. -/
def testDilation : Test →ₗ[ℝ] Test where
  toFun f := ⟨(f : X → ℝ) ∘ S.symm, admissible μ S b hm K hK c hscale hb hc f f.property⟩
  map_add' f g := by
    apply Subtype.ext
    rfl
  map_smul' a f := by
    apply Subtype.ext
    rfl

include hK in
/-- The completed norm of each literal test equals the integral of its signed potential squared. -/
theorem norm_sq_transform (f : Test) :
    ‖J f‖^2 = ∫ x, (AdmissiblePotential.potential μ K f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [AdmissiblePotential.transform_ae_eq μ hK f] with x hx
  simp [hx, pow_two]

local notation "T" => testDilation μ S b hm K hK c hscale hb hc

/-- The actual signed norm scales on the full test space, including null directions. -/
theorem norm_sq_dilation (f : Test) :
    ‖J (T f)‖^2 = (b.toReal*(b*c).toReal^2)*‖J f‖^2 := by
  rw [norm_sq_transform μ K hK, norm_sq_transform μ K hK]
  let F := fun x ↦ (AdmissiblePotential.potential μ K ((f : X → ℝ) ∘ S.symm) x)^2
  change (∫ x, F x ∂μ) = _
  calc
    _ = ∫ x, F x ∂(b • μ.map S) := congrArg (fun m ↦ ∫ x, F x ∂m) hm
    _ = b.toReal * ∫ x, F (S x) ∂μ := by
      rw [integral_smul_measure, smul_eq_mul, integral_map_equiv]
    _ = _ := by
      change b.toReal * (∫ x, (AdmissiblePotential.potential μ K ((f : X → ℝ) ∘ S.symm) (S x))^2 ∂μ) = _
      simp_rw [potential μ S b hm K hK c hscale f f.property.1, mul_pow]
      rw [integral_const_mul, mul_assoc]

/-- Exact signed test renormalization gives an isometry on the original covariance completion. -/
def isometry (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    SobolevCompletion.Hilbert J →ₗᵢ[ℝ] SobolevCompletion.Hilbert J := by
  let A := Real.sqrt b.toReal * (b*c).toReal
  have hA : 0 < A := mul_pos
    (Real.sqrt_pos.mpr (ENNReal.toReal_pos hb0 hb.ne))
    (ENNReal.toReal_pos (mul_ne_zero hb0 hc0) (ENNReal.mul_lt_top hb hc).ne)
  let F := A⁻¹ • ((SobolevCompletion.embed J).comp T)
  apply PAM.IsometricCompletionTransport.completed J F
  intro f
  change ‖A⁻¹ • SobolevCompletion.embed J (T f)‖ = ‖J f‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA)]
  have hnorm : ‖SobolevCompletion.embed J (T f)‖ = A*‖J f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hA.le (norm_nonneg _))).mp
    rw [SobolevCompletion.norm_embed_sq, norm_sq_dilation μ S b hm K hK c hscale hb hc, mul_pow]
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

/-- The completed isometry has exactly the normalized test action. -/
theorem isometry_embed (hb0 : b ≠ 0) (hc0 : c ≠ 0) (f : Test) :
    isometry μ S b hm K hK c hscale hb hc hb0 hc0 (SobolevCompletion.embed J f) =
      (Real.sqrt b.toReal * (b*c).toReal)⁻¹ • SobolevCompletion.embed J (T f) := by
  unfold isometry
  exact PAM.IsometricCompletionTransport.completed_mk J _ _ f

end BCCK.AdmissibleCovarianceDilation
