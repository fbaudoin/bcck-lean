module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Exact \(L^2\) bound for translating a scalar primitive -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

namespace BCCK.ScalarPrimitiveTranslation

local notation "ν" => (volume : Measure ℝ)
local notation "μ" => ((volume : Measure ℝ).restrict (Ioc 0 1))

private theorem translate_integrable {g : ℝ → ℝ} (hg : Integrable g ν) (a : ℝ) :
    Integrable (fun r ↦ g (a+r)) ν := by
  rw [← memLp_one_iff_integrable] at hg ⊢
  exact hg.comp_measurePreserving (measurePreserving_add_left volume a)

/-- Jensen on a unit interval followed by translation invariance of volume. -/
theorem integral_sq_increment_le {f g : ℝ → ℝ}
    (hf : MemLp f 2 ν) (hgm : Measurable g) (hg : MemLp g 2 ν)
    (hprimitive : ∀ x y, f y - f x = ∫ r in x..y, g r)
    (a : ℝ) :
    (∫ x, (f (x+a)-f x)^2) ≤ a^2 * ∫ x, (g x)^2 := by
  by_cases ha : a = 0
  · simp [ha]
  let F (q : ℝ × ℝ) : ℝ := (g (q.1+a*q.2))^2
  have hFm : Measurable F := (hgm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).pow_const 2
  have hFnn (x y : ℝ) : 0 ≤ F (x,y) := sq_nonneg _
  have hν : Integrable (fun x ↦ (g x)^2) ν := hg.integrable_sq
  let hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    norm_num
  have hF : Integrable F ((ν).prod μ) := by
    apply (integrable_prod_iff' hFm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · simpa only [F, add_comm _ (a*y)] using translate_integrable hν (a*y)
    · have hh (y : ℝ) : (∫ x, ‖F (x,y)‖) = ∫ x, (g x)^2 := by
        simp_rw [Real.norm_of_nonneg (hFnn _ _)]
        exact integral_add_right_eq_self (fun x ↦ (g x)^2) (a*y)
      simp_rw [hh]
      exact integrable_const _
  have hJ (x : ℝ) :
      (∫ y, g (x+a*y) ∂μ)^2 ≤ ∫ y, F (x,y) ∂μ := by
    have hsub : Integrable (fun y ↦ F (x,y)) μ :=
      ((integrable_comp_mul_left_iff (fun r ↦ (g (x+r))^2) ha).2
        (translate_integrable hν x)).integrableOn
    have hrow : Integrable (fun y ↦ g (x+a*y)) μ :=
      ((memLp_two_iff_integrable_sq
        (hgm.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable).2
        hsub).integrable (by norm_num)
    exact ((by decide : Even (2:ℕ)).convexOn_pow (𝕜 := ℝ)).map_integral_le
      ((continuous_id.pow 2).continuousOn) isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hrow hsub
  have hpoint (x : ℝ) :
      (f (x+a)-f x)^2 ≤ a^2 * ∫ y, F (x,y) ∂μ := by
    rw [hprimitive]
    have hh := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := (1:ℝ)) g a x
    rw [mul_zero,add_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,smul_eq_mul] at hh
    rw [← hh,mul_pow]
    exact mul_le_mul_of_nonneg_left (hJ x) (sq_nonneg _)
  have hleft : Integrable (fun x ↦ (f (x+a)-f x)^2) ν :=
    ((hf.comp_measurePreserving (measurePreserving_add_right volume a)).sub hf).integrable_sq
  calc
    _ ≤ ∫ x, a^2 * ∫ y, F (x,y) ∂μ :=
      integral_mono hleft (hF.integral_prod_left.const_mul _) hpoint
    _ = _ := by
      rw [integral_const_mul]
      change a^2 * (∫ x, ∫ y, F (x,y) ∂μ) = _
      rw [integral_integral_swap (f := fun x y ↦ F (x,y)) (by exact hF)]
      simp_rw [show ∀ y : ℝ, (∫ x, F (x,y)) = ∫ x, (g x)^2 from fun y ↦
        integral_add_right_eq_self (fun x ↦ (g x)^2) (a*y)]
      simp

end BCCK.ScalarPrimitiveTranslation
