module
public import BCCK.RieszNoiseDilation

/-! # Scalar pullback on the physical image of the original completed Riesz space -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace BCCK.RieszSpatialDilationPhysical

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [SFinite μ] (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ) (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hs : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (γ : ℝ)

local notation "K" => RieszKernel.kernel γ p
local notation "hK" => RieszKernel.measurable γ p hp
local notation "J" => AdmissiblePotential.transform μ hK
local notation "R" => SobolevCompletion.realization J
local notation "U" => RieszNoiseDilation.spatial μ S a b ha hb hm p hp hs γ
local notation "W" => RieszNoiseDilation.whiteSpatial μ S b hb hm
local notation "T" => RieszNoiseDilation.test μ S a b ha hb hm p hp hs γ

/-- After applying the Riesz potential, the actual normalized spatial transport
is exactly the usual original scalar normalized pullback. -/
theorem commute (h : RieszSobolev.Sobolev μ γ p hp) : R (U h) = W (R h) := by
  refine (SobolevCompletion.denseRange_embed J).induction_on h
    (isClosed_eq ((R).continuous.comp (U).continuous) ((W).continuous.comp (R).continuous)) ?_
  intro f
  rw [show SobolevCompletion.embed J f = RieszSobolev.embed μ γ p hp f from rfl,
    RieszNoiseDilation.spatial_embed]
  change R ((Real.sqrt b*a^γ)⁻¹ • SobolevCompletion.embed J (T f)) =
    W (R (SobolevCompletion.embed J f))
  rw [map_smul, SobolevCompletion.realization_embed, SobolevCompletion.realization_embed]
  have hQ : QuasiMeasurePreserving S.symm μ μ := ⟨S.symm.measurable,by
    rw [MeasuredHeatDilation.inverse_map μ S b hm]
    exact Measure.smul_absolutelyContinuous⟩
  have h₁ := Lp.coeFn_smul ((Real.sqrt b*a^γ)⁻¹) (J (T f))
  have h₂ := AdmissiblePotential.transform_ae_eq μ hK (T f)
  have h₃ := RieszNoiseDilation.whiteSpatial_ae μ S b hb hm (J f)
  have h₄ := hQ.ae_eq_comp (AdmissiblePotential.transform_ae_eq μ hK f)
  apply Lp.ext
  filter_upwards [h₁,h₂,h₃,h₄] with x h₁ h₂ h₃ h₄
  change (J f) (S.symm x) = AdmissiblePotential.potential μ K f (S.symm x) at h₄
  rw [h₁,Pi.smul_apply,h₂,h₃,h₄,smul_eq_mul]
  have h := AdmissibleCovarianceDilation.potential μ S (ENNReal.ofReal b) hm K hK
    (ENNReal.ofReal (a^γ*b⁻¹)) (HeatDilationRiesz.kernel_dilated p hp S S.measurable a b
      ha hb hs γ) f f.property.1 (S.symm x)
  have hpos := Real.rpow_pos_of_pos ha γ
  have hfactor : (ENNReal.ofReal b * ENNReal.ofReal (a^γ*b⁻¹)).toReal = a^γ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le,
      ENNReal.toReal_ofReal (mul_pos hpos (inv_pos.mpr hb)).le]
    field_simp [hb.ne']
  rw [S.apply_symm_apply,hfactor] at h
  change (Real.sqrt b*a^γ)⁻¹ * AdmissiblePotential.potential μ K (f ∘ S.symm) x = _
  rw [h, mul_inv, mul_assoc, ← mul_assoc (a^γ)⁻¹, inv_mul_cancel₀ hpos.ne', one_mul]

end BCCK.RieszSpatialDilationPhysical
