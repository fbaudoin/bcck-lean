module
public import BCCK.EuclideanGaussianHeat

/-! # Positive-time continuity and source heat bounds on Euclidean space -/

@[expose] public section

open MeasureTheory
noncomputable section

namespace BCCK.EuclideanGaussianHeat

/-- Genuine joint heat continuity at every positive time. -/
theorem continuousOn_kernel (n : ℕ) :
    ContinuousOn (fun a : ℝ × (Space n × Space n) ↦ kernel a.1 a.2.1 a.2.2)
      {a | 0 < a.1} := by
  let S : Set (ℝ × (Space n × Space n)) := {a | 0 < a.1}
  change ContinuousOn (fun a : ℝ × (Space n × Space n) ↦ kernel a.1 a.2.1 a.2.2) S
  apply ContinuousOn.congr (f := fun a : ℝ × (Space n × Space n) ↦
    (Real.sqrt (4 * Real.pi * a.1))⁻¹ ^ n * Real.exp (-(dist a.2.1 a.2.2)^2/(4*a.1)))
  · have hpref : Continuous (fun a : ℝ × (Space n × Space n) ↦ Real.sqrt (4*Real.pi*a.1)) :=
      Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)
    have he : Continuous (fun a : ℝ × (Space n × Space n) ↦ -(dist a.2.1 a.2.2)^2) :=
      (((continuous_fst.comp continuous_snd).dist
        (continuous_snd.comp continuous_snd)).pow 2).neg
    apply ((hpref.continuousOn.inv₀ fun a ha ↦
      (Real.sqrt_pos.mpr (mul_pos (by positivity) ha)).ne').pow n).mul
    apply Real.continuous_exp.comp_continuousOn
    exact he.continuousOn.div (continuous_const.mul continuous_fst).continuousOn
      (fun a ha ↦ (mul_pos (by positivity : (0:ℝ) < 4) ha).ne')
  · intro a ha
    exact kernel_formula a.1 ha a.2.1 a.2.2

/-- The same original Gaussian kernel has the exact source scaling in time and distance. -/
theorem power_formula {n : ℕ} (t : ℝ) (ht : 0 < t) (x y : Space n) :
    kernel t x y = (Real.sqrt (4*Real.pi))⁻¹ ^ n *
      t^(-(n:ℝ)/2) * Real.exp (-((1/4:ℝ) * (dist x y)^2/t)) := by
  rw [kernel_formula t ht x y, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4*Real.pi),
    mul_inv, mul_pow, show -(n:ℝ)/2 = -((n:ℝ)/2) by ring,
    Real.rpow_neg ht.le, Real.rpow_div_two_eq_sqrt _ ht.le,
    Real.rpow_natCast]
  rw [show -(dist x y)^2/(4*t) = -((1/4:ℝ)*(dist x y)^2/t) by
    field_simp]
  simp only [inv_pow]

/-- The exact source two-sided sub-Gaussian bounds with walk dimension two. -/
theorem subgaussian (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t > 0, ∀ x y : Space n,
      c * t ^ (-(n:ℝ)/2) *
        Real.exp (-(C*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) ≤ kernel t x y ∧
      kernel t x y ≤ C * t ^ (-(n:ℝ)/2) *
        Real.exp (-(c*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) := by
  let A := (Real.sqrt (4*Real.pi))⁻¹ ^ n
  have hA : 0 < A := by dsimp [A]; positivity
  let c := min A (1/4)
  let C := max A (1/4)
  have hc : 0 < c := lt_min hA (by norm_num)
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro t ht x y
  rw [power_formula t ht x y]
  simp only [Real.rpow_two, show (1 : ℝ)/(2-1) = 1 by norm_num, Real.rpow_one]
  let F := t^(-(n:ℝ)/2)
  let Q := (dist x y)^2/t
  change c*F*Real.exp (-(C*Q)) ≤ A*F*Real.exp (-((1/4:ℝ)*(dist x y)^2/t)) ∧
    A*F*Real.exp (-((1/4:ℝ)*(dist x y)^2/t)) ≤ C*F*Real.exp (-(c*Q))
  rw [mul_div_assoc]
  have hF : 0 ≤ F := Real.rpow_nonneg ht.le _
  have hQ : 0 ≤ Q := div_nonneg (sq_nonneg _) ht.le
  constructor
  · apply mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) hF)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ)))
      (Real.exp_pos _).le (mul_nonneg hA.le hF)
  · apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hF)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ)))
      (Real.exp_pos _).le (mul_nonneg hC.le hF)

end BCCK.EuclideanGaussianHeat
