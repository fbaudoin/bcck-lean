module
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Normalized pullback on L² under an exact measure dilation -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.ScaledMeasureL2
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (μ : Measure X) (S : X ≃ᵐ X) (b : ℝ≥0∞) (hmap : μ.map S.symm = b • μ)
  (hb : b ≠ ∞)

omit [NormedSpace ℝ H] in
include hmap hb in
/-- Pullback along the inverse scaling preserves membership after the finite measure factor. -/
theorem memLp (f : Lp H 2 μ) : MemLp (fun x ↦ f (S.symm x)) 2 μ := by
  apply S.symm.memLp_map_measure_iff.mp
  rw [hmap]
  exact (Lp.memLp f).smul_measure hb

local notation "B" => memLp μ S b hmap hb

/-- The unnormalized pullback on actual L² classes. -/
def pullback : Lp H 2 μ →ₗ[ℝ] Lp H 2 μ where
  toFun f := (B f).toLp (fun x ↦ f (S.symm x))
  map_add' f g := by
    apply Lp.ext
    have hq : QuasiMeasurePreserving S.symm μ μ :=
      ⟨S.symm.measurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
    have he := hq.ae (Lp.coeFn_add f g)
    filter_upwards [(B (f+g)).coeFn_toLp, (B f).coeFn_toLp, (B g).coeFn_toLp,
      Lp.coeFn_add ((B f).toLp (fun x ↦ f (S.symm x))) ((B g).toLp (fun x ↦ g (S.symm x))),he]
      with x hfg hf hg hsum hx
    exact hfg.trans (hx.trans ((congrArg₂ (· + ·) hf.symm hg.symm).trans hsum.symm))
  map_smul' a f := by
    apply Lp.ext
    have hq : QuasiMeasurePreserving S.symm μ μ :=
      ⟨S.symm.measurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
    have he := hq.ae (Lp.coeFn_smul a f)
    filter_upwards [(B (a • f)).coeFn_toLp, (B f).coeFn_toLp,
      Lp.coeFn_smul a ((B f).toLp (fun x ↦ f (S.symm x))),he] with x haf hf hs hx
    exact haf.trans (hx.trans ((congrArg (a • ·) hf.symm).trans hs.symm))

local notation "T" => pullback μ S b hmap hb

/-- The genuine pullback retains the square-root measure scaling in its norm. -/
theorem norm_pullback (f : Lp H 2 μ) : ‖T f‖ = Real.sqrt b.toReal * ‖f‖ := by
  change ‖(B f).toLp ((f : X → H) ∘ S.symm)‖ = Real.sqrt b.toReal * ‖f‖
  rw [Lp.norm_toLp]
  rw [← S.symm.measurableEmbedding.eLpNorm_map_measure, hmap,
    eLpNorm_smul_measure_of_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) _ _
      (Lp.aestronglyMeasurable f), smul_eq_mul,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, Lp.norm_def f]
  norm_num

/-- Exactly normalized transport on the original genuine L² space. -/
def isometry (hb0 : b ≠ 0) : Lp H 2 μ →ₗᵢ[ℝ] Lp H 2 μ where
  __ := (Real.sqrt b.toReal)⁻¹ • T
  norm_map' f := by
    have hpos : 0 < Real.sqrt b.toReal :=
      Real.sqrt_pos.mpr (ENNReal.toReal_pos hb0 hb)
    change ‖(Real.sqrt b.toReal)⁻¹ • T f‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      norm_pullback μ S b hmap hb, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- The actual isometry is represented by the literal normalized pullback. -/
theorem isometry_ae (hb0 : b ≠ 0) (f : Lp H 2 μ) :
    isometry μ S b hmap hb hb0 f =ᵐ[μ] fun x ↦ (Real.sqrt b.toReal)⁻¹ • f (S.symm x) := by
  change ((Real.sqrt b.toReal)⁻¹ • T f : Lp H 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul (Real.sqrt b.toReal)⁻¹ (T f), (B f).coeFn_toLp]
    with x h hx
  exact h.trans (congrArg ((Real.sqrt b.toReal)⁻¹ • ·) hx)

end BCCK.ScaledMeasureL2
