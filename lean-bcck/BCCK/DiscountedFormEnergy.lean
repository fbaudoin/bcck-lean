module
public import BCCK.SourceClosedFormAssociation

/-! # Uniform discounted one-step bound by the original shifted form -/

@[expose] public section
open MeasureTheory UniformSpace Filter
open scoped Topology NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.DiscountedFormEnergy

/-- The discount denominator controls the step without restricting its size. -/
theorem step_le_mul_discount (h : ℝ) :
    h ≤ (1+h)*(1-Real.exp (-h)) := by
  have he : Real.exp (-h) * (1+h) ≤ 1 := by
    calc
      _ ≤ Real.exp (-h) * Real.exp h :=
        mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp h) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  nlinarith only [he]

/-- For steps at most one the discount denominator is at least half the step. -/
theorem half_step_le_discount (h : ℝ) (hh : 0 < h) (h1 : h ≤ 1) :
    h / 2 ≤ 1 - Real.exp (-h) := by
  have hd : 0 ≤ 1 - Real.exp (-h) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.le))
  have he := (step_le_mul_discount h).trans (mul_le_mul_of_nonneg_right (show 1+h ≤ 2 by linarith) hd)
  linarith

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)

local notation "W" => SemigroupClosedEnergy.Space T hc hcon hsym hadd hzero
local notation "j" => SemigroupClosedEnergy.inclusion T hc hcon hsym hadd hzero
local notation "E" => SemigroupClosedEnergy.energy T hc hcon hsym hadd hzero

/-- The energy of one discounted step is bounded by that step times the
original shifted form norm squared. The unshifted part uses the same form. -/
theorem one_step_le (h : ℝ≥0) (hh : 0 < h) (v : W) :
    inner ℝ (j v) (j v - Real.exp (-(h : ℝ)) • T h (j v)) ≤ (h : ℝ) * ‖v‖^2 := by
  have hh' : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh
  have he := SemigroupClosedEnergy.finiteEnergy_le T hc hcon hsym hadd hzero h hh' v
  have hne := SemigroupClosedEnergy.energy_nonneg T hc hcon hsym hadd hzero v
  have hn := SemigroupClosedEnergy.norm_sq T hc hcon hsym hadd hzero v
  rw [SemigroupEnergyEstimates.finiteEnergy,SourceSemigroupKernelSymmetry.extend,
    Real.toNNReal_coe,div_le_iff₀ hh',real_inner_self_eq_norm_sq] at he
  have ha : 1-Real.exp (-(h : ℝ)) ≤ (h : ℝ) := by linarith [Real.add_one_le_exp (-(h : ℝ))]
  have hb : Real.exp (-(h : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hn]
  calc
    _ = (1-Real.exp (-(h : ℝ))) * ‖j v‖^2 +
        Real.exp (-(h : ℝ)) * (‖j v‖^2-inner ℝ (j v) (T h (j v))) := by ring
    _ ≤ (h : ℝ) * ‖j v‖^2 + Real.exp (-(h : ℝ)) * (E v v * (h : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
        (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    _ ≤ (h : ℝ) * ‖j v‖^2 + 1 * (E v v * (h : ℝ)) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hb (mul_nonneg hne hh'.le)) _
    _ = _ := by ring

end Generic

end BCCK.DiscountedFormEnergy
