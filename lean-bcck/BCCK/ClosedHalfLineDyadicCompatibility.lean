module

public import BCCK.NestedIntervalDyadicEnergy
public import BCCK.ClosedHalfLineEvenEnergy
public import BCCK.EuclideanGaussianGradientForm
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Agreement of the dyadic graph limits with the reflecting energy on smooth tests -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineDyadicCompatibility

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
open ClosedHalfLineClosedForm ClosedHalfLineEvenEnergy ClosedHalfLineEvenExtension
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure Line)
local notation "j" => ClosedHalfLineClosedForm.inclusion
local notation "J" => EuclideanGaussianClosedForm.inclusion 1

private theorem axisIso_symm_eq (x : Line) : axisIso.symm x = x 0 := by
  apply axisIso.injective
  rw [axisIso.apply_symm_apply, axisIso_apply, axis_eta]

private theorem deriv_sq_even {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (x : ℝ) :
    (deriv f (-x))^2 = (deriv f x)^2 := by
  have hh := deriv_comp_neg (f := f) (x := x)
  rw [show (fun r ↦ f (-r)) = f by funext r; exact he r] at hh
  rw [hh, neg_sq]

private theorem integrable_deriv_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hK : HasCompactSupport f) : Integrable (fun r ↦ (deriv f r)^2) volume := by
  apply Continuous.integrable_of_hasCompactSupport ((hf.continuous_deriv le_rfl).pow 2)
  simpa only [pow_two, Pi.mul_apply] using (hK.deriv.mul_left (f := deriv f))

private theorem half_full_deriv_sq {f : ℝ → ℝ}
    (hI : Integrable (fun r ↦ (deriv f r)^2) volume) (he : ∀ x, f (-x) = f x) :
    (∫ r, (deriv f r)^2) = 2 * ∫ r in Ioi 0, (deriv f r)^2 := by
  let e : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  let F : ℝ → ℝ := fun r ↦ (deriv f r)^2
  have hflip := e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    F (Ioi (0:ℝ))
  have hpre : e ⁻¹' Ioi (0:ℝ) = Iio 0 := by
    ext r
    change 0 < -r ↔ r < 0
    exact neg_pos
  rw [hpre] at hflip
  change (∫ r in Iio (0:ℝ), F (-r)) = ∫ r in Ioi (0:ℝ), F r at hflip
  simp_rw [show ∀ r, F (-r) = F r from deriv_sq_even he] at hflip
  change (∫ r, F r) = 2 * ∫ r in Ioi (0:ℝ), F r
  have hs := integral_add_compl (measurableSet_Iio (a := (0:ℝ))) hI
  rw [compl_Iio] at hs
  rw [← hs, integral_Ici_eq_integral_Ioi, hflip, two_mul]

/-- On the original closed reflecting form, every compact \(C^1\) test with
an even \(C^1\) extension has exactly the scalar positive-half gradient energy. -/
theorem energy_eq_deriv (u : SpaceOfForm) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hK : HasCompactSupport f) (he : ∀ x, f (-x) = f x)
    (hu : (j u : HalfLine → ℝ) =ᵐ[μ] fun y ↦ f y) :
    energy u u = ∫ r in Ioi (0:ℝ), (deriv f r)^2 := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  let G : Line → ℝ := c • (f ∘ axisIso.symm)
  have hcont : ContDiff ℝ 1 (f ∘ axisIso.symm) :=
    hf.comp axisIso.symm.toContinuousLinearEquiv.contDiff
  have hG : ContDiff ℝ 1 G := ContDiff.const_smul c hcont
  have hGK : HasCompactSupport G := (hK.comp_homeomorph axisIso.symm.toHomeomorph).smul_left
  have hJ : (J (extendEnergy u) : Line → ℝ) =ᵐ[ν] G := by
    rw [inclusion_extend]
    filter_upwards [coe_isometry (j u), quasi_fold.ae_eq_comp hu] with x hx hf'
    change isometry (j u) x = c * f (axisIso.symm x)
    change j u (fold x) = f |x 0| at hf'
    rw [hx, hf', axisIso_symm_eq]
    congr 1
    rcases le_or_gt 0 (x 0) with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg hn, he]
  have hnorm (r : ℝ) : ‖fderiv ℝ G (axisIso r)‖^2 = c^2 * (deriv f r)^2 := by
    let L : Line →L[ℝ] ℝ := axisIso.symm.toContinuousLinearEquiv
    have hD : fderiv ℝ (f ∘ axisIso.symm) (axisIso r) = (fderiv ℝ f r).comp L := by
      change fderiv ℝ (f ∘ L) (axisIso r) = _
      rw [fderiv_comp (axisIso r), L.fderiv]
      · change (fderiv ℝ f (axisIso.symm (axisIso r))).comp L = _
        rw [axisIso.symm_apply_apply]
      · exact (hf.differentiable one_ne_zero).differentiableAt
      · exact L.differentiableAt
    change ‖fderiv ℝ (c • (f ∘ axisIso.symm)) (axisIso r)‖^2 = _
    rw [fderiv_const_smul_field]
    change ‖c • fderiv ℝ (f ∘ axisIso.symm) (axisIso r)‖^2 = _
    rw [hD, norm_smul]
    change (‖c‖ * ‖(fderiv ℝ f r).comp (axisIso.symm : Line →L[ℝ] ℝ)‖)^2 = _
    rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, ← norm_deriv_eq_norm_fderiv,
      mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have heq := (EuclideanGaussianGradientForm.energy_eq_gradient 1 (extendEnergy u) G hJ hG hGK)
  rw [energy_self] at heq
  rw [heq, ← axisIso.measurePreserving.integral_comp axisIso.toMeasurableEquiv.measurableEmbedding]
  change (∫ r, ‖fderiv ℝ G (axisIso r)‖^2) = _
  simp_rw [hnorm]
  rw [integral_const_mul, half_full_deriv_sq (integrable_deriv_sq hf hK) he]
  have hscale : c^2 = 1/2 := by
    change ((Real.sqrt 2)⁻¹)^2 = _
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hscale]
  ring

/-- First refine each actual dyadic blowup interval, then exhaust the half-line.
The target is the energy of the given reflecting form vector. -/
theorem graph_limits_exhaust_form (u : SpaceOfForm) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hK : HasCompactSupport f) (he : ∀ x, f (-x) = f x)
    (hu : (j u : HalfLine → ℝ) =ᵐ[μ] fun y ↦ f y) :
    (∀ m : ℕ, Tendsto (NestedIntervalDyadicEnergy.graphEnergy ((2:ℝ)^m) f) atTop
      (𝓝 (∫ r in 0..(2:ℝ)^m, (deriv f r)^2))) ∧
    Tendsto (fun m : ℕ ↦ ∫ r in 0..(2:ℝ)^m, (deriv f r)^2) atTop (𝓝 (energy u u)) := by
  refine ⟨fun m ↦ NestedIntervalDyadicEnergy.tendsto_blowup_graphEnergy m hf, ?_⟩
  rw [energy_eq_deriv u hf hK he hu]
  exact intervalIntegral_tendsto_integral_Ioi 0 (integrable_deriv_sq hf hK).integrableOn
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

end BCCK.ClosedHalfLineDyadicCompatibility
