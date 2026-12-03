module
public import BCCK.GasketHeatDilation
public import BCCK.GasketHeatUnitDiagonal

/-! # The original heat-kernel lower bound on and near the diagonal at every scale -/

@[expose] public section
open Set
open scoped NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatDiagonalScaling
open GasketDilationSpace GasketDimensions GasketHeatKernel
open GasketHeatEvaluation GasketLocalResistance

local notation "a" => (hausdorff / walk)

theorem heat_exponent_pos : 0 < a := div_pos positive_hausdorff positive_walk

theorem five_rpow : (5:ℝ)^a = 3 := by
  rw [GasketDimensions.ratio, Real.rpow_def_of_pos (by norm_num : 0 < (5:ℝ))]
  rw [show Real.log 5 * (Real.log 3 / Real.log 5) = Real.log 3 by
    field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 5)).ne']]
  exact Real.exp_log (by norm_num)

variable (S : Semigroup)

/-- Exact integer heat dilation upgrades the literal fixed-time-band estimate to all times. -/
theorem diagonal_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ x : Space,
      c * t^(-a) ≤ kernel S t x x := by
  obtain ⟨T,c,hT,hc,hpos⟩ := GasketHeatUnitDiagonal.diagonal_small_time S
  let L := T/5
  have hL : 0 < L := by unfold L; positivity
  refine ⟨c * L^a, mul_pos hc (Real.rpow_pos_of_pos hL _),fun t ht x ↦ ?_⟩
  obtain ⟨n,hn₁,hn₂⟩ := exists_mem_Ioc_zpow (x := t/L) (y := (5:ℝ))
    (by positivity) (by norm_num)
  let b := (5:ℝ)^n
  have hb : 0 < b := zpow_pos (by norm_num) _
  have hbn : b ≤ t/L := hn₁.le
  have htn : t / b ≤ T := by
    apply (div_le_iff₀ hb).mpr
    have h := (div_le_iff₀ hL).mp hn₂
    rw [zpow_add₀ (by norm_num : (5:ℝ) ≠ 0),zpow_one] at h
    change t ≤ b*5*L at h
    unfold L at h
    linarith
  let y := (dilation n).symm x
  have hy : dilation n y = x := (dilation n).apply_symm_apply x
  have hs : 0 < t / b := div_pos ht hb
  have hk := GasketHeatDilation.kernel_dilation S n (t / b) hs y y
  change kernel S (b*(t/b)) (dilation n y) (dilation n y) =
    (3:ℝ)^(-n) * kernel S (t/b) y y at hk
  rw [hy, mul_div_cancel₀ _ hb.ne'] at hk
  have hscale : b ^ (-a) = (3:ℝ)^(-n) := by
    change ((5:ℝ)^n)^(-a) = (3:ℝ)^(-n)
    rw [Real.rpow_neg hb.le, ← Real.rpow_zpow_comm (by norm_num : (0:ℝ) ≤ 5),
      five_rpow,zpow_neg]
  have hpower : (t/L)^(-a) ≤ b^(-a) :=
    Real.rpow_le_rpow_of_nonpos hb hbn (neg_nonpos.mpr heat_exponent_pos.le)
  rw [Real.div_rpow ht.le hL.le,Real.rpow_neg hL.le,div_inv_eq_mul,hscale] at hpower
  rw [hk]
  calc
    c * L^a * t^(-a) = (t^(-a) * L^a) * c := by ring
    _ ≤ (3:ℝ)^(-n) * c := mul_le_mul_of_nonneg_right hpower hc.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpos (t/b) hs htn y)
      (zpow_nonneg (by norm_num) _)

/-- A radius proportional to the walk scale keeps heat-kernel oscillation below half its diagonal. -/
theorem near_diagonal_lower :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ t : ℝ, 0 < t → ∀ x y : Space,
      GasketIntrinsicMetric.distance x y ≤ η * t^(1/walk) →
      c * t^(-a) ≤ kernel S t x y := by
  obtain ⟨c,hc,hdiag⟩ := diagonal_lower S
  let K := resistanceConstant
  have hK : 0 < K := resistanceConstant_pos
  have hρ := resistanceExponent_pos
  let q := (c / (4*K^2)) ^ (resistanceExponent)⁻¹
  have hq : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have hqρ : q^resistanceExponent = c / (4*K^2) :=
    Real.rpow_inv_rpow (by positivity) hρ.ne'
  refine ⟨c/2,q/2,half_pos hc,half_pos hq,fun t ht x y hxy ↦ ?_⟩
  let r := q * t^(1/walk)
  have hr : 0 < r := mul_pos hq (Real.rpow_pos_of_pos ht _)
  have hball : y ∈ GasketBallVolume.ball x r := by
    change GasketIntrinsicMetric.distance y x < r
    rw [GasketIntrinsicMetric.distance_comm y x]
    apply hxy.trans_lt
    exact mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos ht _)
  let s : ℝ≥0 := ⟨t/2,(half_pos ht).le⟩
  have hs : 0 < s := half_pos ht
  have hst : 2*(s:ℝ) = t := by change 2*(t/2)=t; ring
  have hco : (coefficient r)^2 = (c/4) * (t * t^(-a)) := by
    unfold coefficient
    rw [mul_pow,← Real.rpow_mul_natCast hr.le]
    norm_num
    change K^2 * ((q * t^(1/walk))^resistanceExponent) = _
    rw [Real.mul_rpow hq.le (Real.rpow_nonneg ht.le _), hqρ,← Real.rpow_mul ht.le]
    have hExp : (1/walk) * resistanceExponent = 1 - a := by
      rw [GasketHeatEvaluation.exponent_eq]
      field_simp [positive_walk.ne']
    rw [hExp,sub_eq_add_neg,Real.rpow_add ht,Real.rpow_one]
    field_simp [hK.ne']
  have hsmall : (coefficient r)^2 ≤ (s:ℝ) * kernel S (2*(s:ℝ)) x x / 2 := by
    rw [hco,hst]
    change _ ≤ (t/2) * kernel S t x x / 2
    have hd := mul_le_mul_of_nonneg_left (hdiag t ht x) ht.le
    linarith
  have hh := GasketHeatLocalLower.half_diagonal_of_radius S s hs x y r hr hball hsmall
  rw [hst] at hh
  linarith [hdiag t ht x]

end BCCK.GasketHeatDiagonalScaling
