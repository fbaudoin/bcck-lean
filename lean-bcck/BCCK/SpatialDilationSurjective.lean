module

public import BCCK.RieszNoiseDilation

/-! # Surjectivity of the spatial dilation on the original noise Hilbert spaces -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.AdmissibleCovarianceDilation

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X ≃ᵐ X) (b : ℝ≥0∞)

private theorem inverse_map (hm : μ = b • μ.map S) : μ.map S.symm = b • μ := by
  have h := congrArg (Measure.map S.symm) hm
  rw [Measure.map_smul (hf := S.symm.measurable.aemeasurable),
    Measure.map_map S.symm.measurable S.measurable] at h
  simpa only [S.symm_comp_self, Measure.map_id] using h

private theorem inverse_balance (hm : μ = b • μ.map S) (hb : b ≠ ∞) (hb0 : b ≠ 0) :
    μ = b⁻¹ • μ.map S.symm := by
  rw [inverse_map μ S b hm, smul_smul, ENNReal.inv_mul_cancel hb0 hb, one_smul]

variable [SFinite μ] (hm : μ = b • μ.map S)
  (K : X → X → ℝ≥0∞) (hK : Measurable (Function.uncurry K))
  (c : ℝ≥0∞) (hscale : ∀ x y, K (S x) (S y) = c * K x y)
  (hb : b < ∞) (hc : c < ∞) (hb0 : b ≠ 0) (hc0 : c ≠ 0)

local notation "Test" => AdmissibleTests.space μ hK
local notation "J" => AdmissiblePotential.transform μ hK
local notation "T" => testDilation μ S b hm K hK c hscale hb hc

include hb0 hc0 in
/-- Every full signed admissible test has an admissible inverse-coordinate preimage. -/
theorem testDilation_surjective : Function.Surjective T := by
  intro f
  have hki (x y : X) : K (S.symm x) (S.symm y) = c⁻¹ * K x y := by
    have hk := hscale (S.symm x) (S.symm y)
    simp only [S.apply_symm_apply] at hk
    rw [hk, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc.ne, one_mul]
  let g : Test := testDilation μ S.symm b⁻¹ (inverse_balance μ S b hm hb.ne hb0)
    K hK c⁻¹ hki (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hb0)) (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc0)) f
  refine ⟨g, Subtype.ext ?_⟩
  ext x
  change (f : X → ℝ) (S (S.symm x)) = (f : X → ℝ) x
  rw [S.apply_symm_apply]

/-- The normalized isometry is onto the actual complete covariance Hilbert space. -/
theorem isometry_surjective :
    Function.Surjective (isometry μ S b hm K hK c hscale hb hc hb0 hc0) := by
  let U := isometry μ S b hm K hK c hscale hb hc hb0 hc0
  let A := Real.sqrt b.toReal * (b*c).toReal
  have hA : A ≠ 0 := (mul_pos
    (Real.sqrt_pos.mpr (ENNReal.toReal_pos hb0 hb.ne))
    (ENNReal.toReal_pos (mul_ne_zero hb0 hc0) (ENNReal.mul_lt_top hb hc).ne)).ne'
  have hsub : Set.range (SobolevCompletion.embed J) ⊆ Set.range U := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := testDilation_surjective μ S b hm K hK c hscale hb hc hb0 hc0 f
    refine ⟨A • SobolevCompletion.embed J g, ?_⟩
    rw [map_smul, isometry_embed, hg, smul_smul]
    change (A * A⁻¹) • SobolevCompletion.embed J f = _
    rw [mul_inv_cancel₀ hA, one_smul]
  have hclosed : IsClosed (Set.range U) :=
    U.isometry.isUniformInducing.isComplete_range.isClosed
  intro y
  change y ∈ Set.range U
  rw [← hclosed.closure_eq]
  exact closure_mono hsub ((SobolevCompletion.denseRange_embed J) y)

end BCCK.AdmissibleCovarianceDilation

namespace BCCK.ScaledMeasureL2

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (μ : Measure X) (S : X ≃ᵐ X) (b : ℝ≥0∞)
  (hmap : μ.map S.symm = b • μ) (hb : b ≠ ∞) (hb0 : b ≠ 0)

/-- The literal normalized pullback is onto the original product or spatial (L^2) space. -/
theorem isometry_surjective : Function.Surjective (isometry (H := H) μ S b hmap hb hb0) := by
  intro f
  have hmapS : μ.map S = b⁻¹ • μ := by
    have h := congrArg (Measure.map S) hmap
    rw [Measure.map_smul (hf := S.measurable.aemeasurable),
      Measure.map_map S.measurable S.symm.measurable, S.self_comp_symm, Measure.map_id] at h
    calc
      _ = b⁻¹ • (b • μ.map S) := by rw [smul_smul, ENNReal.inv_mul_cancel hb0 hb, one_smul]
      _ = _ := congrArg (b⁻¹ • ·) h.symm
  let A := Real.sqrt b.toReal
  have hA : A ≠ 0 := (Real.sqrt_pos.mpr (ENNReal.toReal_pos hb0 hb)).ne'
  have hm := (memLp μ S.symm b⁻¹ hmapS (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hb0)).ne f).const_smul A
  let g := hm.toLp (fun x ↦ A • f (S x))
  refine ⟨g, Lp.ext ?_⟩
  have hq : QuasiMeasurePreserving S.symm μ μ :=
    ⟨S.symm.measurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  have hrep : g =ᵐ[μ] (fun x ↦ A • f (S x)) := hm.coeFn_toLp
  filter_upwards [isometry_ae μ S b hmap hb hb0 g, hq.ae_eq_comp hrep] with x hx hg
  change g (S.symm x) = A • f (S (S.symm x)) at hg
  change _ = A⁻¹ • g (S.symm x) at hx
  rw [hx, hg, S.apply_symm_apply, smul_smul, inv_mul_cancel₀ hA, one_smul]

end BCCK.ScaledMeasureL2

namespace BCCK.RieszNoiseDilation

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
  (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (α : ℝ)

/-- The original white spatial transformation is a surjective linear isometry. -/
theorem whiteSpatial_surjective : Function.Surjective (whiteSpatial μ S b hb hm) :=
  ScaledMeasureL2.isometry_surjective μ S (ENNReal.ofReal b)
    (MeasuredHeatDilation.inverse_map μ S b hm) ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr hb))

variable [SFinite μ]

/-- The original colored spatial transformation is a surjective linear isometry. -/
theorem spatial_surjective : Function.Surjective (spatial μ S a b ha hb hm p hp hscale α) :=
  AdmissibleCovarianceDilation.isometry_surjective μ S (ENNReal.ofReal b) hm
    (RieszKernel.kernel α p) (RieszKernel.measurable α p hp) (ENNReal.ofReal (a^α * b⁻¹))
    (HeatDilationRiesz.kernel_dilated p hp S S.measurable a b ha hb hscale α)
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top (ne_of_gt (ENNReal.ofReal_pos.mpr hb))
    (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos ha _) (inv_pos.mpr hb))))

end BCCK.RieszNoiseDilation
