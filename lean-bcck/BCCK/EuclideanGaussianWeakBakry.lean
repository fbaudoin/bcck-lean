module
public import BCCK.EuclideanGaussianAffinity
public import BCCK.HeatSpatialSmoothing

/-! # Weak Bakry–Émery exponent one for the actual Euclidean heat semigroup -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianWeakBakry

open EuclideanGaussianHeat EuclideanGaussianAffinity
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))

private theorem square_affine (t : ℝ) (ht : 0 < t) (x y : Xₙ) (c : ℝ) :
    (∫ z : Xₙ, (row t x z+c*row t y z)^2 ∂νₙ) =
      1+2*c*Real.exp (-(dist x y)^2/(16*t))+c^2 := by
  have hx : Integrable (fun z : Xₙ ↦ row t x z ^ 2) νₙ := by
    simpa only [row_sq t ht] using integrable_row t x
  have hy : Integrable (fun z : Xₙ ↦ row t y z ^ 2) νₙ := by
    simpa only [row_sq t ht] using integrable_row t y
  have hxy : Integrable (fun z : Xₙ ↦ row t x z*row t y z) νₙ :=
    (row_memLp t ht x).integrable_mul (row_memLp t ht y)
  have h₁ : Integrable (fun z : Xₙ ↦ row t x z ^ 2+(2*c)*(row t x z*row t y z)) νₙ :=
    hx.add (hxy.const_mul (2*c))
  calc
    _ = ∫ z : Xₙ, (row t x z ^ 2+(2*c)*(row t x z*row t y z))+c^2*row t y z^2 ∂νₙ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ ↦ by ring)
    _ = _ := by
      rw [integral_add h₁ (hy.const_mul _),integral_add hx (hxy.const_mul (2*c)),
        integral_const_mul,integral_const_mul,EuclideanGaussianAffinity.integral_mul t ht]
      simp only [row_sq t ht,row_mass t ht,mul_one]

/-- The two original heat rows have a linear total-variation bound at Gaussian scale. -/
theorem l1_difference (t : ℝ) (ht : 0 < t) (x y : Xₙ) :
    (∫ z : Xₙ, |kernel t x z-kernel t y z| ∂νₙ) ≤
      dist x y*t^(-(1:ℝ)/2) := by
  let a := fun z : Xₙ ↦ row t x z
  let b := fun z : Xₙ ↦ row t y z
  let A := Real.exp (-(dist x y)^2/(16*t))
  have ha : MemLp a 2 νₙ := row_memLp t ht x
  have hb : MemLp b 2 νₙ := row_memLp t ht y
  have hminus : MemLp (fun z ↦ a z-b z) (ENNReal.ofReal 2) νₙ := by
    change MemLp (a-b) (ENNReal.ofReal 2) νₙ
    rw [ENNReal.ofReal_ofNat]
    exact ha.sub hb
  have hplus : MemLp (fun z ↦ a z+b z) (ENNReal.ofReal 2) νₙ := by
    change MemLp (a+b) (ENNReal.ofReal 2) νₙ
    rw [ENNReal.ofReal_ofNat]
    exact ha.add hb
  have hH := integral_mul_norm_le_Lp_mul_Lq (Real.holderConjugate_iff.mpr
    ⟨one_lt_two,show (2:ℝ)⁻¹+(2:ℝ)⁻¹=1 by norm_num⟩) hminus hplus
  have hd : (∫ z : Xₙ, ‖a z-b z‖*‖a z+b z‖ ∂νₙ) =
      ∫ z : Xₙ, |kernel t x z-kernel t y z| ∂νₙ := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    change ‖a z-b z‖*‖a z+b z‖ = |kernel t x z-kernel t y z|
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← abs_mul,← row_sq t ht x z,← row_sq t ht y z]
    congr 1
    dsimp [a,b]
    ring
  have hI₁ : (∫ z : Xₙ, ‖a z-b z‖^(2:ℝ) ∂νₙ) = 2-2*A := by
    simp_rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
    have h := square_affine n t ht x y (-1)
    simp only [neg_one_mul,← sub_eq_add_neg] at h
    dsimp [A,a,b]
    linarith
  have hI₂ : (∫ z : Xₙ, ‖a z+b z‖^(2:ℝ) ∂νₙ) = 2+2*A := by
    simp_rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
    have h := square_affine n t ht x y 1
    simp only [one_mul] at h
    dsimp [A,a,b]
    linarith
  rw [hd,hI₁,hI₂,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hH
  refine hH.trans ?_
  have hA₀ : 0 ≤ A := (Real.exp_pos _).le
  have hA₁ : A ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hnear : 2-2*A ≤ (dist x y)^2/(8*t) := by
    have he : -(dist x y)^2/(16*t)+1 ≤ A := Real.add_one_le_exp _
    rw [show -(dist x y)^2/(16*t) = -((dist x y)^2/(8*t))/2 by field_simp; ring] at he
    linarith
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ 2-2*A),
    Real.sq_sqrt (by positivity : 0 ≤ 2+2*A),mul_pow,
    neg_div,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,
    inv_pow,Real.sq_sqrt ht.le]
  calc
    _ ≤ ((dist x y)^2/(8*t))*4 :=
      mul_le_mul hnear (by linarith) (by positivity) (by positivity)
    _ ≤ dist x y ^ 2 * t⁻¹ := by
      rw [← div_eq_mul_inv]
      have h : (dist x y)^2/(8*t)*4 = (dist x y)^2/(2*t) := by field_simp; ring
      rw [h]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- The literal original Euclidean kernel satisfies source wBE with exponent one. -/
theorem estimate : HeatSpatialSmoothing.WeakBakryEmery νₙ (EuclideanGaussianSource.sourceKernel n) 1 2 1 := by
  intro t ht f hf x y
  let p := EuclideanGaussianSource.sourceKernel n
  have hk := EuclideanGaussianSource.properties n
  have hx := HeatSpatialSmoothing.integrable_average νₙ p hk.mass t ht f hf x
  have hy := HeatSpatialSmoothing.integrable_average νₙ p hk.mass t ht f hf y
  have hi : Integrable (fun z : Xₙ ↦ |p t x z-p t y z| * lpNorm f ∞ νₙ) νₙ :=
    ((HeatL2Operator.integrable_kernel_row νₙ (p t) (hk.mass t ht) x).sub
      (HeatL2Operator.integrable_kernel_row νₙ (p t) (hk.mass t ht) y)).abs.mul_const _
  rw [HeatSpatialSmoothing.average,HeatSpatialSmoothing.average,← integral_sub hx hy]
  change ‖∫ z : Xₙ, p t x z * f z-p t y z * f z ∂νₙ‖ ≤ _
  calc
    _ ≤ ∫ z : Xₙ, |p t x z-p t y z| * lpNorm f ∞ νₙ := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_le_lpNorm_exponent_top hf] with z hz
      rw [← sub_mul,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ = (∫ z : Xₙ, |kernel t x z-kernel t y z| ∂νₙ) * lpNorm f ∞ νₙ := by
      rw [integral_mul_const]
      simp only [p,EuclideanGaussianSource.sourceKernel,PositiveTimeHeat.zeroExtend_of_pos _ ht]
    _ ≤ _ := by
      simp only [one_mul,Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (l1_difference n t ht x y) lpNorm_nonneg

end BCCK.EuclideanGaussianWeakBakry
