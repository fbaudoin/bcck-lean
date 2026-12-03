module

public import BCCK.ScalarPrimitiveTranslation
public import BCCK.NestedIntervalReflectedDensity
public import BCCK.EuclideanGaussianDifferenceEnergy

/-! # A square-integrable scalar primitive belongs to the Gaussian energy domain -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GaussianPrimitiveEnergyBound

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
local notation "ν" => (volume : Measure Line)
local notation "γ" => stdGaussian Line
local notation "P" => (EuclideanGaussianSemigroup.semigroup 1).operator

abbrev coord : Line →L[ℝ] ℝ := axisIso.symm.toContinuousLinearEquiv

private theorem coord_apply_axis (r : ℝ) : coord (axisIso r) = r :=
  axisIso.symm_apply_apply r

theorem integral_gaussian_coord_sq : (∫ z, (coord z)^2 ∂γ) = 1 := by
  have h := variance_dual_stdGaussian coord
  rw [variance_eq_integral coord.continuous.aemeasurable, integral_strongDual_stdGaussian coord] at h
  change (∫ z, (coord z-0)^2 ∂γ) = ‖(axisIso.symm : Line →L[ℝ] ℝ)‖^2 at h
  simpa only [sub_zero, LinearIsometryEquiv.norm_toContinuousLinearMap, one_pow] using h

/-- Uniform finite Gaussian energy of a scalar primitive with \(L^2\) derivative. -/
theorem finiteEnergy_le (F : Lp ℝ 2 ν) {f g : ℝ → ℝ}
    (hF : (F : Line → ℝ) =ᵐ[ν] f ∘ coord)
    (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hprim : ∀ x y, f y-f x = ∫ r in x..y, g r) (t : ℝ) (ht : 0 < t) :
    SemigroupEnergyEstimates.finiteEnergy P t F ≤ ∫ r, (g r)^2 := by
  let a := Real.sqrt (2*t)
  let W (q : Line × Line) := (F q.1 - F (q.1 + a • q.2))^2
  let S : ℝ := ∫ r, (g r)^2
  have ha : a^2 = 2*t := Real.sq_sqrt (by positivity)
  have hf : MemLp f 2 volume := by
    apply MemLp.ae_eq _ ((Lp.memLp F).comp_measurePreserving axisIso.measurePreserving)
    filter_upwards [axisIso.measurePreserving.quasiMeasurePreserving.ae_eq_comp hF] with r hr
    change F (axisIso r) = f r
    exact hr.trans (congrArg f (coord_apply_axis r))
  have hWm : Measurable W := by
    have hm : Measurable (F : Line → ℝ) := (Lp.stronglyMeasurable F).measurable
    exact ((hm.comp measurable_fst).sub (hm.comp (by fun_prop))).pow_const 2
  have hrow (z : Line) : Integrable (fun x ↦ W (x,z)) ν :=
    ((Lp.memLp F).sub ((Lp.memLp F).comp_measurePreserving
      (measurePreserving_add_right ν (a • z)))).integrable_sq
  have hbound (z : Line) : (∫ x, W (x,z)) ≤ (a*coord z)^2 * S := by
    let v := a • z
    have heq : (fun x ↦ W (x,z)) =ᵐ[ν]
        fun x ↦ (f (coord x+a*coord z)-f (coord x))^2 := by
      filter_upwards [hF, (measurePreserving_add_right ν v).quasiMeasurePreserving.ae_eq_comp hF]
        with x h₁ h₂
      change F x = f (coord x) at h₁
      change F (x+v) = f (coord (x+v)) at h₂
      change (F x-F (x+v))^2 = _
      rw [h₁, h₂, coord.map_add]
      change (f (coord x)-f (coord x+coord (a • z)))^2 = _
      rw [coord.map_smul, smul_eq_mul]
      ring
    rw [integral_congr_ae heq]
    rw [← axisIso.measurePreserving.integral_comp axisIso.toMeasurableEquiv.measurableEmbedding]
    change (∫ r, (f (coord (axisIso r)+a*coord z)-f (coord (axisIso r)))^2) ≤ _
    simp_rw [coord_apply_axis]
    exact ScalarPrimitiveTranslation.integral_sq_increment_le hf hgm hg hprim (a*coord z)
  have hfactor (z : Line) : (a*coord z)^2 * S = (a^2*S)*(coord z)^2 := by ring
  have hiG : Integrable (fun z : Line ↦ (a*coord z)^2 * S) γ := by
    have hi := (IsGaussian.memLp_dual γ coord 2 (by norm_num)).integrable_sq
    simp_rw [hfactor]
    exact hi.const_mul (a^2*S)
  have hi : Integrable W ((ν).prod γ) := by
    apply (integrable_prod_iff' hWm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hrow, hiG.mono' hWm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_⟩
    apply Eventually.of_forall
    intro z
    have hnorm (x : Line) : ‖W (x,z)‖ = W (x,z) := Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hnorm]
    have hn : 0 ≤ ∫ x : Line, W (x,z) := integral_nonneg (fun _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact hbound z
  have he := EuclideanGaussianDifferenceEnergy.finite_energy 1 t.toNNReal (Real.toNNReal_pos.mpr ht) F
  rw [Real.coe_toNNReal _ ht.le] at he
  change SemigroupEnergyEstimates.finiteEnergy P t F = (∫ x, ∫ z, W (x,z) ∂γ)/(2*t) at he
  rw [he, integral_integral_swap (f := fun (x z : Line) ↦ W (x,z)) (by exact hi),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∫ z, (a*coord z)^2 * S ∂γ :=
      integral_mono hi.integral_prod_right hiG hbound
    _ = S*(2*t) := by
      simp_rw [hfactor]
      rw [integral_const_mul, integral_gaussian_coord_sq, mul_one, ha, mul_comm]

end BCCK.GaussianPrimitiveEnergyBound
