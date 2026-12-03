module
public import BCCK.ContractiveOperatorExponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Vector estimates for commuting bounded contraction evolutions -/

@[expose] public section
open Set
noncomputable section

namespace BCCK.ContractiveExponentialComparison
open ContractiveOperatorExponential

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
local notation "L" => (H →L[ℝ] H)

theorem operator_deriv (A : L) (t : ℝ) :
    HasDerivAt (evolution A) (evolution A t * A) t :=
  hasDerivAt_exp_smul_const A t

theorem orbit_deriv (A : L) (t : ℝ) (f : H) :
    HasDerivAt (fun s : ℝ ↦ evolution A s f) (evolution A t (A f)) t :=
  (operator_deriv A t).clm_apply (hasDerivAt_const t f) |>.congr_deriv (by simp)

theorem orbit_continuous (A : L) (f : H) : Continuous (fun t : ℝ ↦ evolution A t f) :=
  continuous_iff_continuousAt.mpr (fun t ↦ (orbit_deriv A t f).continuousAt)

theorem differentiated_pair (A B : L) (h : Commute A B) (T s : ℝ) (f : H) :
    HasDerivAt (fun r : ℝ ↦ evolution A (T-r) (evolution B r f))
      (evolution A (T-s) (evolution B s ((B-A) f))) s := by
  have hA := (operator_deriv A (T-s)).scomp s
    ((hasDerivAt_const s T).sub (hasDerivAt_id s))
  have hB := orbit_deriv B s f
  have hh := hA.clm_apply hB
  apply hh.congr_deriv
  have hc : Commute A (evolution B s) := (h.smul_right s).exp_right
  have hcf := DFunLike.congr_fun hc.eq f
  change A (evolution B s f) = evolution B s (A f) at hcf
  simp only [zero_sub, neg_smul, one_smul, neg_apply,
    mul_apply_eq_comp, sub_apply, map_sub]
  rw [hcf]
  abel

omit [CompleteSpace H] in
theorem apply_norm_le (A : L) (hA : ∀ t ≥ 0, ‖evolution A t‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (f : H) : ‖evolution A t f‖ ≤ ‖f‖ :=
  ((evolution A t).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) (hA t ht))

/-- The difference on a vector is controlled by the difference of the two generators
on that vector, uniformly on bounded nonnegative time intervals. -/
theorem difference_bound (A B : L) (h : Commute A B)
    (hA : ∀ t ≥ 0, ‖evolution A t‖ ≤ 1)
    (hB : ∀ t ≥ 0, ‖evolution B t‖ ≤ 1) (T : ℝ) (hT : 0 ≤ T) (f : H) :
    ‖evolution B T f-evolution A T f‖ ≤ T*‖(B-A) f‖ := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ ↦ evolution A (T-r) (evolution B r f))
    (f' := fun r ↦ evolution A (T-r) (evolution B r ((B-A) f)))
    (s := Icc 0 T)
    (fun r _ ↦ (differentiated_pair A B h T r f).hasDerivWithinAt)
    (C := ‖(B-A) f‖)
    (fun r hr ↦ (apply_norm_le A hA _ (sub_nonneg.mpr hr.2) _).trans
      (apply_norm_le B hB _ hr.1 _))
    (convex_Icc 0 T) ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩
  simpa only [sub_self,sub_zero,evolution_zero,one_apply_eq_self,
    Real.norm_eq_abs,abs_of_nonneg hT,mul_comm ‖(B-A) f‖ T] using hb

end BCCK.ContractiveExponentialComparison
