module
public import BCCK.EuclideanGaussianSource

/-! # Exact affinity of two original Euclidean Gaussian transition rows -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianAffinity

open EuclideanGaussianHeat

variable {n : ℕ}
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))

/-- The pointwise positive square root of the literal heat row. -/
def row (t : ℝ) (x z : Xₙ) : ℝ := Real.sqrt (kernel t x z)

theorem row_sq (t : ℝ) (ht : 0 < t) (x z : Xₙ) : row t x z ^ 2 = kernel t x z :=
  Real.sq_sqrt (positive t ht x z).le

theorem row_memLp (t : ℝ) (ht : 0 < t) (x : Xₙ) : MemLp (row t x) 2 νₙ := by
  have hm : Continuous (kernel t x) := (continuousOn_kernel n).comp_continuous
    (show Continuous (fun z : Xₙ ↦ (t,(x,z))) by fun_prop) (fun _ ↦ ht)
  apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp hm).aestronglyMeasurable).mpr
  refine (integrable_row t x).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  change kernel t x z = ‖row t x z‖^2
  rw [Real.norm_of_nonneg (show 0 ≤ row t x z from Real.sqrt_nonneg _),row_sq t ht]

private def normalization (n : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (4*Real.pi*t))⁻¹^n

private theorem normalization_pos (n : ℕ) (t : ℝ) (ht : 0 < t) :
    0 < normalization n t := by unfold normalization; positivity

private theorem row_scaled (t : ℝ) (ht : 0 < t) (x z : Xₙ) :
    row t x z = (Real.sqrt (normalization n t) / normalization n (2*t)) * kernel (2*t) x z := by
  have h₂t : 0 < 2*t := by positivity
  rw [row,kernel_formula t ht,kernel_formula (2*t) h₂t]
  change Real.sqrt (normalization n t * Real.exp (-(dist x z)^2/(4*t))) =
    _ * (normalization n (2*t) * _)
  rw [Real.sqrt_mul (normalization_pos n t ht).le,← Real.exp_half]
  rw [show (-(dist x z)^2/(4*t))/2 = -(dist x z)^2/(4*(2*t)) by field_simp]
  field_simp [(normalization_pos n (2*t) h₂t).ne']

/-- The scalar product of the square-root heat rows is exactly the Gaussian
affinity, for every pair of starting points. -/
theorem integral_mul (t : ℝ) (ht : 0 < t) (x y : Xₙ) :
    (∫ z : Xₙ, row t x z * row t y z ∂νₙ) = Real.exp (-(dist x y)^2/(16*t)) := by
  let a := Real.sqrt (normalization n t) / normalization n (2*t)
  have he (u v : Xₙ) : (∫ z : Xₙ, row t u z * row t v z ∂νₙ) =
      a^2 * kernel (2*t+2*t) u v := by
    rw [← (chapman (2*t) (2*t) (by positivity) (by positivity) u v).2,← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    change row t u z * row t v z = a^2 * (kernel (2*t) u z*kernel (2*t) z v)
    rw [row_scaled t ht u z,row_scaled t ht v z,symmetric (2*t) (by positivity) v z]
    dsimp [a]
    ring
  have hdiag : a^2 * normalization n (2*t+2*t) = 1 := by
    have hd := he x x
    simp_rw [← pow_two, row_sq t ht, row_mass t ht x] at hd
    rw [kernel_formula _ (by positivity),dist_self] at hd
    simpa only [normalization,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,
      Real.exp_zero,mul_one] using hd.symm
  rw [he x y,kernel_formula _ (by positivity)]
  change a^2 * (normalization n (2*t+2*t) * _) = _
  rw [← mul_assoc,hdiag,one_mul]
  congr 1
  ring

end BCCK.EuclideanGaussianAffinity
