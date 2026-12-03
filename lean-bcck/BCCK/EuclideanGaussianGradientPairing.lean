module
public import BCCK.EuclideanGaussianGradientForm
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # The actual Gaussian form has the standard gradient pairing on compact tests -/

@[expose] public section
open MeasureTheory InnerProductSpace Filter
open scoped InnerProductSpace Gradient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianGradientPairing

open EuclideanGaussianHeat EuclideanGaussianClosedForm EuclideanGaussianGradientForm
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))

private theorem diagonal_gradient (u : SpaceOfForm n) (g : Xₙ → ℝ)
    (hu : (inclusion n u : Xₙ → ℝ) =ᵐ[νₙ] g) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    energy n u u = ∫ x : Xₙ, ‖∇ g x‖^2 ∂νₙ := by
  rw [energy_eq_gradient n u g hu hg hgc]
  simp only [gradient,LinearIsometryEquiv.norm_map]

private theorem continuous_gradient {g : Xₙ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (∇ g) :=
  (toDual ℝ Xₙ).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)

private theorem compact_gradient {g : Xₙ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (∇ g) :=
  (hg.fderiv ℝ).mono (fun x hx ↦ by
    contrapose hx
    simp only [Function.notMem_support] at hx ⊢
    rw [gradient,hx,map_zero])

/-- On the same original closed form space, the bilinear energy is the usual
Lebesgue integral of the scalar product of gradients of compactly supported C¹ tests. -/
theorem energy_eq_integral_inner (u v : SpaceOfForm n) (g h : Xₙ → ℝ)
    (hu : (inclusion n u : Xₙ → ℝ) =ᵐ[νₙ] g)
    (hv : (inclusion n v : Xₙ → ℝ) =ᵐ[νₙ] h)
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
    energy n u v = ∫ x : Xₙ, ⟪∇ g x, ∇ h x⟫_ℝ ∂νₙ := by
  have hsum : (inclusion n (u+v) : Xₙ → ℝ) =ᵐ[νₙ] (g+h) := by
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (hu.add hv)
  have hp := diagonal_gradient n (u+v) (g+h) hsum (hg.add hh) (hgc.add hhc)
  have ha := diagonal_gradient n u g hu hg hgc
  have hb := diagonal_gradient n v h hv hh hhc
  have hgrad (x : Xₙ) : ∇ (g+h) x = ∇ g x + ∇ h x := by
    simp only [gradient, fderiv_add (hg.differentiable one_ne_zero x)
      (hh.differentiable one_ne_zero x), map_add]
  have hi : Integrable (fun x : Xₙ ↦ ⟪∇ g x, ∇ h x⟫_ℝ) νₙ := by
    apply ((continuous_gradient n hg).inner (continuous_gradient n hh)).integrable_of_hasCompactSupport
    apply (compact_gradient n hgc).mono
    intro x hx
    contrapose hx
    simp only [Function.notMem_support] at hx ⊢
    rw [hx,inner_zero_left]
  have hsq (j : Xₙ → ℝ) (hj : ContDiff ℝ 1 j) (hjc : HasCompactSupport j) :
      Integrable (fun x : Xₙ ↦ ‖∇ j x‖^2) νₙ := by
    apply ((continuous_gradient n hj).norm.pow 2).integrable_of_hasCompactSupport
    apply (compact_gradient n hjc).mono
    intro x hx
    contrapose hx
    simp only [Function.notMem_support] at hx ⊢
    change ‖∇ j x‖^2 = 0
    rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  simp_rw [hgrad,norm_add_sq_real] at hp
  have hfirst : Integrable (fun x : Xₙ ↦ ‖∇ g x‖^2 + 2 * ⟪∇ g x, ∇ h x⟫_ℝ) νₙ :=
    (hsq g hg hgc).add (hi.const_mul 2)
  rw [integral_add hfirst (hsq h hh hhc), integral_add (hsq g hg hgc) (hi.const_mul 2),
    integral_const_mul] at hp
  have hem (a b : SpaceOfForm n) : energy n a b =
      inner ℝ a b - inner ℝ (inclusion n a) (inclusion n b) := rfl
  rw [hem] at hp ha hb ⊢
  simp only [map_add,inner_add_left,inner_add_right] at hp
  rw [show inner ℝ v u = inner ℝ u v from real_inner_comm _ _,
    show inner ℝ (inclusion n v) (inclusion n u) = inner ℝ (inclusion n u) (inclusion n v) from
      real_inner_comm _ _] at hp
  linarith

end BCCK.EuclideanGaussianGradientPairing
