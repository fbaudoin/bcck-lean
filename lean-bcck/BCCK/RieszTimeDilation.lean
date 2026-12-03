module
public import BCCK.RieszKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Exact positive dilation of the extended original Riesz kernel -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.RieszTimeDilation

variable {X : Type*} [MeasurableSpace X]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))

include hp in
/-- Scaling the time parameter scales the extended factor kernel, including infinite values. -/
theorem kernel_eq (γ a : ℝ) (ha : 0 < a) (x y : X) :
    RieszKernel.kernel γ (fun t ↦ p (a*t)) x y =
      ENNReal.ofReal (a^(-γ)) * RieszKernel.kernel γ p x y := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let φ := fun t : ℝ ↦ a*t
  let F := fun t : ℝ ↦ ENNReal.ofReal (t^(γ-1)*p t x y)
  have hφ : Measurable φ := measurable_const.mul measurable_id
  have hpxy : Measurable (fun t : ℝ ↦ p t x y) :=
    hp.comp (show Measurable (fun t : ℝ ↦ (t,x,y)) from measurable_id.prodMk measurable_const)
  have hF : Measurable F := ((measurable_id.pow_const (γ-1)).mul hpxy).ennreal_ofReal
  have hpre : φ ⁻¹' Ioi 0 = Ioi 0 := by
    ext t
    exact mul_pos_iff_of_pos_left ha
  have hmap : Measure.map φ ν = ENNReal.ofReal (a⁻¹) • ν := by
    have h := Measure.restrict_map (μ := volume) hφ (measurableSet_Ioi (a := (0:ℝ)))
    rw [hpre] at h
    unfold ν
    rw [← h]
    change (Measure.map (fun t : ℝ ↦ a*t) volume).restrict (Ioi 0) = _
    rw [Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), Measure.restrict_smul]
  let d := (a^(γ-1))⁻¹
  have hd : 0 < d := inv_pos.mpr (Real.rpow_pos_of_pos ha _)
  have he : (∫⁻ t, ENNReal.ofReal (t^(γ-1)*p (a*t) x y) ∂ν) =
      ENNReal.ofReal d * ∫⁻ t, F (φ t) ∂ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [← ENNReal.ofReal_mul hd.le]
    congr 1
    change t^(γ-1)*p (a*t) x y = (a^(γ-1))⁻¹*((a*t)^(γ-1)*p (a*t) x y)
    rw [Real.mul_rpow ha.le ht.le,← mul_assoc,← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne',one_mul]
  have hcoeff : d*a⁻¹ = a^(-γ) := by
    dsimp only [d]
    rw [← Real.rpow_neg ha.le, ← Real.rpow_neg_one, ← Real.rpow_add ha]
    congr 1
    ring
  unfold RieszKernel.kernel
  change _ * (∫⁻ t, _ ∂ν) = _ * (_ * (∫⁻ t, F t ∂ν))
  rw [he,← lintegral_map hF hφ,hmap,lintegral_smul_measure,smul_eq_mul,
    ← mul_assoc (ENNReal.ofReal d),← ENNReal.ofReal_mul hd.le,hcoeff]
  ac_rfl

end BCCK.RieszTimeDilation
