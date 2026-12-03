module
public import BCCK.HeatDilationRiesz
public import BCCK.AdmissibleCovarianceDilation
public import BCCK.MeasuredHeatDilation
public import BCCK.SpacetimeNoiseDilation
public import BCCK.RieszSobolev

/-! # Genuine full colored and white noise transports from the heat dilation -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.RieszNoiseDilation
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
  (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (α : ℝ)

local notation "m" => ENNReal.ofReal b
local notation "c" => ENNReal.ofReal (a^α*b⁻¹)
local notation "K" => RieszKernel.kernel α p
local notation "hK" => RieszKernel.measurable α p hp
local notation "H" => RieszSobolev.Sobolev μ α p hp
local notation "J" => RieszSobolev.embed μ α p hp

local notation "hm0" => ne_of_gt (ENNReal.ofReal_pos.mpr hb)
local notation "hcov" => HeatDilationRiesz.kernel_dilated p hp S S.measurable a b ha hb hscale α

/-- Spatial dilation of every original admissible test, including its null directions. -/
def test : RieszSobolev.TestSpace μ α p hp →ₗ[ℝ] RieszSobolev.TestSpace μ α p hp :=
  AdmissibleCovarianceDilation.testDilation μ S m hm K hK c hcov
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The normalized spatial pullback descends on the original Riesz completion. -/
def spatial : H →ₗᵢ[ℝ] H :=
  AdmissibleCovarianceDilation.isometry μ S m hm K hK c hcov
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hm0 (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0 < a^α*b⁻¹ from mul_pos (Real.rpow_pos_of_pos ha _) (inv_pos.mpr hb))))

/-- The normalized spatial action is exact on the full original admissible class. -/
theorem spatial_embed (f : RieszSobolev.TestSpace μ α p hp) :
    spatial μ S a b ha hb hm p hp hscale α (J f) =
      (Real.sqrt b * a^α)⁻¹ • J (test μ S a b ha hb hm p hp hscale α f) := by
  have h := AdmissibleCovarianceDilation.isometry_embed μ S m hm K hK c hcov
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hm0 (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0 < a^α*b⁻¹ from mul_pos (Real.rpow_pos_of_pos ha _) (inv_pos.mpr hb)))) f
  change spatial μ S a b ha hb hm p hp hscale α (J f) =
    (Real.sqrt (ENNReal.ofReal b).toReal * (m*c).toReal)⁻¹ • J (test μ S a b ha hb hm p hp hscale α f) at h
  have he : (m*c).toReal = a^α := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le,
      ENNReal.toReal_ofReal (show 0 < a^α*b⁻¹ from mul_pos (Real.rpow_pos_of_pos ha _) (inv_pos.mpr hb)).le]
    rw [← mul_assoc, mul_comm b, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  rwa [ENNReal.toReal_ofReal hb.le, he] at h

/-- The original spatial white test isometry uses the actual scalar spatial measure. -/
def whiteSpatial : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  ScaledMeasureL2.isometry μ S m (MeasuredHeatDilation.inverse_map μ S b hm)
    ENNReal.ofReal_ne_top hm0

omit [SFinite μ] in
/-- Its original representatives have the literal inverse-coordinate normalization. -/
theorem whiteSpatial_ae (f : Lp ℝ 2 μ) :
    whiteSpatial μ S b hb hm f =ᵐ[μ] fun x ↦ (Real.sqrt b)⁻¹ * f (S.symm x) := by
  have h := ScaledMeasureL2.isometry_ae μ S m (MeasuredHeatDilation.inverse_map μ S b hm)
    ENNReal.ofReal_ne_top hm0 f
  rw [ENNReal.toReal_ofReal hb.le] at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The two transformations are actual joint index laws of the original colored and white noises. -/
theorem colored_law (D : IsonormalData.Data H Ω P) :
    P.map (fun ω f ↦
      D.W (SpacetimeNoiseDilation.isometry a ha (spatial μ S a b ha hb hm p hp hscale α) f) ω) =
        P.map (fun ω f ↦ D.W f ω) :=
  SpacetimeNoiseDilation.noise_law D a ha (spatial μ S a b ha hb hm p hp hscale α)

omit [SFinite μ] in
theorem white_law (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) :
    P.map (fun ω f ↦ D.W (SpacetimeNoiseDilation.isometry a ha (whiteSpatial μ S b hb hm) f) ω) =
      P.map (fun ω f ↦ D.W f ω) :=
  SpacetimeNoiseDilation.noise_law D a ha (whiteSpatial μ S b hb hm)

end BCCK.RieszNoiseDilation
