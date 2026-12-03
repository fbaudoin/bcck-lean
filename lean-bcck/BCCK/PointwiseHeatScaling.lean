module
public import BCCK.HeatRows
public import BCCK.MeasuredHeatDilation
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Pointwise heat scaling from exact measured L² intertwining -/

@[expose] public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace BCCK.PointwiseHeatScaling

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) (S : X ≃ᵐ X) (b : ℝ) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)

/-- The exact measure-scaled pullback isometry used in the intertwining. -/
abbrev pullback : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  ScaledMeasureL2.isometry (H := ℝ) μ S (ENNReal.ofReal b)
    (MeasuredHeatDilation.inverse_map μ S b hm) ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr hb))

include hb hm in
private theorem forward_map : μ.map S = ENNReal.ofReal b⁻¹ • μ := by
  calc
    μ.map S = (ENNReal.ofReal b⁻¹ * ENNReal.ofReal b) • μ.map S := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne',
        ENNReal.ofReal_one, one_smul]
    _ = ENNReal.ofReal b⁻¹ • μ := by rw [← smul_smul, ← hm]

include hm in
private theorem quasi_inverse : QuasiMeasurePreserving S.symm μ μ :=
  ⟨S.symm.measurable, by
    rw [MeasuredHeatDilation.inverse_map μ S b hm]
    exact Measure.smul_absolutelyContinuous⟩

private theorem pullback_ae (f : (Lp ℝ 2 μ)) :
    ((pullback μ S b hb hm) f : X → ℝ) =ᵐ[μ] fun z ↦ (Real.sqrt b)⁻¹ * f (S.symm z) := by
  simpa only [ENNReal.toReal_ofReal hb.le,smul_eq_mul] using
    (ScaledMeasureL2.isometry_ae μ S (ENNReal.ofReal b)
      (MeasuredHeatDilation.inverse_map μ S b hm) ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr hb).ne' f)

private theorem surjective_pullback : Function.Surjective (pullback μ S b hb hm) := by
  intro f
  have hmem : MemLp (fun z ↦ f (S z)) 2 μ :=
    ScaledMeasureL2.memLp μ S.symm (ENNReal.ofReal b⁻¹)
      (forward_map μ S b hb hm) ENNReal.ofReal_ne_top f
  let g : (Lp ℝ 2 μ) := hmem.toLp (fun z ↦ f (S z))
  refine ⟨Real.sqrt b • g, Lp.ext ?_⟩
  have hq := quasi_inverse μ S b hm
  filter_upwards [pullback_ae μ S b hb hm (Real.sqrt b • g),
    hq.ae (Lp.coeFn_smul (Real.sqrt b) g), hq.ae hmem.coeFn_toLp] with z hU hg hf
  change ((pullback μ S b hb hm) (Real.sqrt b • g)) z = f z
  rw [hU]
  change (Real.sqrt b • g : (Lp ℝ 2 μ)) (S.symm z) = Real.sqrt b • g (S.symm z) at hg
  change g (S.symm z) = f (S (S.symm z)) at hf
  rw [hg,hf,smul_eq_mul,S.apply_symm_apply,← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne',one_mul]

variable [TopologicalSpace X] [Measure.IsOpenPosMeasure μ]
  (hS : Continuous S.symm)
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (hcont : ∀ t > 0, Continuous (fun z : X × X ↦ p t z.1 z.2))
  (P : ℝ → (Lp ℝ 2 μ) →L[ℝ] (Lp ℝ 2 μ))
  (hkernel : ∀ t > 0, ∀ f : (Lp ℝ 2 μ), (P t f : X → ℝ) =ᵐ[μ]
    fun x ↦ ∫ y, p t x y * f y ∂μ)
  (c : ℝ) (hc : 0 < c)
  (hP : ∀ t > 0, (P t).comp ((pullback μ S b hb hm)).toContinuousLinearMap =
    ((pullback μ S b hb hm)).toContinuousLinearMap.comp (P (c*t)))

include hkernel in
omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
private theorem kernel_row_ae (t : ℝ) (ht : 0 < t) (f : (Lp ℝ 2 μ)) :
    (P t f : X → ℝ) =ᵐ[μ] fun x ↦ inner ℝ (HeatRows.row μ p hp hsym hCK t ht x) f := by
  apply (hkernel t ht f).trans
  apply Filter.Eventually.of_forall
  intro x
  change (∫ y, p t x y * f y ∂μ) = inner ℝ (HeatRows.row μ p hp hsym hCK t ht x) f
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  exact integral_congr_ae ((HeatRows.row_ae μ p hp hsym hCK t ht x).mono
    (fun y hy ↦ congrArg (fun v : ℝ ↦ v * f y) hy.symm))

include hS hcont hkernel hc hP in
/-- The actual full-support row pairing identity after the first upgrade from AE. -/
theorem row_pairing (t : ℝ) (ht : 0 < t) (x : X) (f : (Lp ℝ 2 μ)) :
    inner ℝ (HeatRows.row μ p hp hsym hCK t ht (S x)) ((pullback μ S b hb hm) f) =
      (Real.sqrt b)⁻¹ * inner ℝ (HeatRows.row μ p hp hsym hCK (c*t) (mul_pos hc ht) x) f := by
  have hct : 0 < c*t := mul_pos hc ht
  have hq := quasi_inverse μ S b hm
  have hae : (fun z ↦ inner ℝ (HeatRows.row μ p hp hsym hCK t ht z) ((pullback μ S b hb hm) f)) =ᵐ[μ]
      (fun z ↦ (Real.sqrt b)⁻¹ * inner ℝ (HeatRows.row μ p hp hsym hCK (c*t) hct (S.symm z)) f) := by
    filter_upwards [kernel_row_ae μ p hp hsym hCK P hkernel t ht ((pullback μ S b hb hm) f),
      pullback_ae μ S b hb hm (P (c*t) f),
      hq.ae (kernel_row_ae μ p hp hsym hCK P hkernel (c*t) hct f)] with z hrow hU hctrow
    have he : P t ((pullback μ S b hb hm) f) = (pullback μ S b hb hm) (P (c*t) f) :=
      DFunLike.congr_fun (hP t ht) f
    change (P (c*t) f) (S.symm z) = inner ℝ (HeatRows.row μ p hp hsym hCK (c*t) hct (S.symm z)) f at hctrow
    rw [← hrow,he,hU,hctrow]
  have htcont := HeatRows.continuous_row μ p hp hsym hCK t ht (hcont (t+t) (add_pos ht ht))
  have hctcont := HeatRows.continuous_row μ p hp hsym hCK (c*t) hct
    (hcont (c*t+c*t) (add_pos hct hct))
  have he := Measure.eq_of_ae_eq hae (htcont.inner continuous_const)
    (continuous_const.mul ((hctcont.comp hS).inner continuous_const))
  simpa only [S.symm_apply_apply] using congrFun he (S x)

include hS hp hsym hCK hcont hkernel hc hP in
/-- Exact heat scaling at every pair of original points, with the original
kernel representatives and their inverse mass multiplier. -/
theorem kernel_scaling (t : ℝ) (ht : 0 < t) (x y : X) :
    p t (S x) (S y) = b⁻¹ * p (c*t) x y := by
  have hct : 0 < c*t := mul_pos hc ht
  have he : HeatRows.row μ p hp hsym hCK t ht (S x) = (Real.sqrt b)⁻¹ • (pullback μ S b hb hm) (HeatRows.row μ p hp hsym hCK (c*t) hct x) := by
    apply ext_inner_right ℝ
    intro g
    obtain ⟨f,rfl⟩ := surjective_pullback μ S b hb hm g
    rw [real_inner_smul_left, LinearIsometry.inner_map_map]
    exact row_pairing μ S b hb hm hS p hp hsym hCK hcont P hkernel c hc hP t ht x f
  have hsq : (Real.sqrt b)⁻¹ * (Real.sqrt b)⁻¹ = b⁻¹ := by
    rw [← mul_inv, ← pow_two,Real.sq_sqrt hb.le]
  have hq := quasi_inverse μ S b hm
  have hae : p t (S x) =ᵐ[μ] fun z ↦ b⁻¹ * p (c*t) x (S.symm z) := by
    filter_upwards [HeatRows.row_ae μ p hp hsym hCK t ht (S x),
      Lp.coeFn_smul (Real.sqrt b)⁻¹ ((pullback μ S b hb hm) (HeatRows.row μ p hp hsym hCK (c*t) hct x)), pullback_ae μ S b hb hm (HeatRows.row μ p hp hsym hCK (c*t) hct x),
      hq.ae (HeatRows.row_ae μ p hp hsym hCK (c*t) hct x)] with z htrow hs hU hctrow
    change (HeatRows.row μ p hp hsym hCK (c*t) hct x) (S.symm z) = p (c*t) x (S.symm z) at hctrow
    rw [← htrow, he, hs, Pi.smul_apply, smul_eq_mul, hU, hctrow, ← mul_assoc, hsq]
  have hl : Continuous (p t (S x)) :=
    (hcont t ht).comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun z ↦ b⁻¹ * p (c*t) x (S.symm z)) :=
    continuous_const.mul ((hcont (c*t) hct).comp (continuous_const.prodMk hS))
  simpa only [S.symm_apply_apply] using congrFun (Measure.eq_of_ae_eq hae hl hr) (S y)

end BCCK.PointwiseHeatScaling
