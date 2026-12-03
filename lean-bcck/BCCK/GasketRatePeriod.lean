module
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact log-period of a gasket Lyapunov family under the one-step scaling law -/

@[expose] public section
noncomputable section
namespace BCCK.GasketRatePeriod

/-- The source period uses the actual logarithmic walk and Hausdorff exponents. -/
theorem periodic_of_one_step (Λ : ℝ → ℝ) (α : ℝ)
    (hgap : 0 < (1+2*α)*Real.log 5-Real.log 3)
    (hscale : ∀ b > 0, Λ (b * ((5:ℝ)^(1+2*α)/3)^(1/2:ℝ)) = 5 * Λ b) :
    Function.Periodic
      (fun s ↦ Real.exp (-(2*(Real.log 5/Real.log 2) /
        ((1+2*α)*(Real.log 5/Real.log 2)-Real.log 3/Real.log 2))*s) * Λ (Real.exp s))
      (((1+2*α)*Real.log 5-Real.log 3)/2) := by
  let A := (1+2*α)*Real.log 5-Real.log 3
  let a := 2*(Real.log 5/Real.log 2) /
    ((1+2*α)*(Real.log 5/Real.log 2)-Real.log 3/Real.log 2)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hA : A ≠ 0 := hgap.ne'
  have ha : a*(A/2) = Real.log 5 := by
    dsimp only [a]
    have he : (1+2*α)*(Real.log 5/Real.log 2)-Real.log 3/Real.log 2 = A/Real.log 2 := by
      dsimp only [A]
      ring
    rw [he]
    field_simp
  have hd : 0 < (5:ℝ)^(1+2*α)/3 :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  have hstep : Real.exp (A/2) = ((5:ℝ)^(1+2*α)/3)^(1/2:ℝ) := by
    rw [Real.rpow_def_of_pos hd, Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (by norm_num), Real.log_rpow (by norm_num)]
    congr 1
    dsimp only [A]
    ring
  intro s
  change Real.exp (-a*(s+A/2))*Λ (Real.exp (s+A/2)) = Real.exp (-a*s)*Λ (Real.exp s)
  rw [Real.exp_add s, hstep, hscale _ (Real.exp_pos s)]
  rw [show -a*(s+A/2) = -a*s + -(a*(A/2)) by ring, Real.exp_add, ha,
    Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 5)]
  ring

end BCCK.GasketRatePeriod
