module

public import BCCK.GasketCompactIndicatorHeat
public import BCCK.GasketSharpWeakBakryEmery
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue

/-! # No exponent above the resistance exponent can smooth the canonical gasket heat -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketWeakBakryEmeryOptimality
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketIntrinsicMetric
open GasketCompactCrossingPower GasketCompactIndicatorHeat

local notation "μ" => normalized
local notation "P" => HeatSpatialSmoothing.average normalized GasketCanonicalHeat.kernel
local notation "fK" => GasketCompactIndicatorHeat.indicator

/-- The compact crossing decreases faster than time for every exponent above resistance. -/
theorem superlinear_crossing (κ : ℝ) (hκ : 0 < κ) (h : walk < κ+hausdorff) :
    ∃ A M e₁ e₂ : ℝ, 0 < A ∧ 0 ≤ M ∧ 1 < e₁ ∧ 1 < e₂ ∧
      ∀ (t : ℝ≥0), 0 < t → crossing κ t ≤ ENNReal.ofReal
        (A*(t:ℝ)^e₁+M*(t:ℝ)^e₂) := by
  have hκd : 0 < κ+hausdorff := positive_walk.trans h
  have hlo : 1/(κ+hausdorff) < 1/walk :=
    div_lt_div_of_pos_left zero_lt_one positive_walk h
  let a := (1/(κ+hausdorff)+1/walk)/2
  have hapos : 0 < a :=
    div_pos (add_pos (one_div_pos.mpr hκd) (one_div_pos.mpr positive_walk)) two_pos
  have ha1 : 1/(κ+hausdorff) < a := by dsimp [a]; linarith
  have ha2 : a < 1/walk := by dsimp [a]; linarith
  let δ := 1/walk-a
  have hδ : 0 < δ := sub_pos.mpr ha2
  let q := κ+2/δ
  have hq : κ < q := lt_add_of_pos_right _ (div_pos two_pos hδ)
  obtain ⟨A,M,hA,hM,hpow⟩ := power_bound κ q hκ hq
  let e₁ := a*(κ+hausdorff)
  let e₂ := q/walk+a*(κ-q)
  have he₁ : 1 < e₁ := (div_lt_iff₀ hκd).mp ha1
  have he₂ : 1 < e₂ := by
    have he : e₂ = q*δ+a*κ := by dsimp [e₂,δ]; ring
    have hqδ : q*δ = κ*δ+2 := by
      dsimp only [q]
      rw [add_mul,div_mul_cancel₀ _ hδ.ne']
    rw [he,hqδ]
    linarith only [mul_nonneg hκ.le hδ.le,mul_nonneg hapos.le hκ.le]
  refine ⟨A,M,e₁,e₂,hA,hM,he₁,he₂,fun t ht ↦ ?_⟩
  have ht' : 0 < (t:ℝ) := ht
  let R := (t:ℝ)^a
  have hR : 0 < R := Real.rpow_pos_of_pos ht' a
  apply (hpow t ht R hR).trans_eq
  congr 1
  dsimp only [R,e₁,e₂]
  rw [← Real.rpow_mul ht'.le,← Real.rpow_mul ht'.le,mul_assoc M,← Real.rpow_add ht']

/-- A superlinear real increment forces the ordinary derivative to vanish. -/
private theorem derivative_zero_of_increment (F : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ F s) (A M e₁ e₂ : ℝ)
    (h₁ : 1 < e₁) (h₂ : 1 < e₂)
    (h : ∀ t > 0, |F s-F (s+t)| ≤ A*t^e₁+M*t^e₂) : deriv F s = 0 := by
  have hp (e : ℝ) (he : 0 < e) :
      Tendsto (fun t : ℝ ↦ t^e) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 e (.inr he.le)
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa only [Real.zero_rpow he.ne'] using h
  have hU : Tendsto (fun t : ℝ ↦ A*t^(e₁-1)+M*t^(e₂-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((hp _ (sub_pos.mpr h₁)).const_mul A).add ((hp _ (sub_pos.mpr h₂)).const_mul M)
  have hS : Tendsto (fun t : ℝ ↦ |t⁻¹*(F (s+t)-F s)|) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) _ hU
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hd := h t ht'
    rw [abs_mul,abs_of_pos (inv_pos.mpr ht'),abs_sub_comm (F (s+t)) (F s)]
    apply (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ht'.le)).trans_eq
    rw [show e₁-1=e₁+(-1) by ring,show e₂-1=e₂+(-1) by ring,
      Real.rpow_add ht',Real.rpow_add ht',Real.rpow_neg_one]
    ring
  have hT := hf.hasDerivAt.tendsto_slope_zero_right.abs
  simp only [smul_eq_mul] at hT
  exact abs_eq_zero.mp (tendsto_nhds_unique hT hS)

/-- Every weak Bakry–Émery exponent for the original intrinsic distance is at
most the literal logarithmic resistance exponent. -/
theorem exponent_le (κ : ℝ)
    (hW : ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ f : Space → ℝ, MemLp f ∞ μ →
      ∀ x y : Space, |P t f x-P t f y| ≤
        C*(distance x y)^κ*t^(-(κ/walk))*lpNorm f ∞ μ) :
    κ ≤ walk-hausdorff := by
  by_contra! hκ
  have hκ0 : 0 < κ := (sub_pos.mpr hausdorff_lt_walk).trans hκ
  have hκw : walk < κ+hausdorff := by linarith
  obtain ⟨A,M,e₁,e₂,hA,hM,he₁,he₂,hcross⟩ := superlinear_crossing κ hκ0 hκw
  obtain ⟨C,hC,hW⟩ := hW
  obtain ⟨D,hD,hcmp⟩ := GasketMetricComparison.comparable
  have hzero (s : ℝ) (hs : 0 < s) : deriv overlap s = 0 := by
    let J := C*D^κ*s^(-(κ/walk))*lpNorm fK ∞ μ
    have hJ : 0 ≤ J :=
      mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hD.le _))
        (Real.rpow_nonneg hs.le _)) lpNorm_nonneg
    have hL (x y : Space) : |profile s x-profile s y| ≤ J*(dist x y)^κ := by
      have hh := hW s hs fK indicator_memLp_top x y
      have hd := Real.rpow_le_rpow ENNReal.toReal_nonneg (hcmp x y).2 hκ0.le
      rw [Real.mul_rpow hD.le (dist_nonneg (x := x) (y := y))] at hd
      apply hh.trans
      calc
        _ ≤ C*(D^κ*(dist x y)^κ)*s^(-(κ/walk))*lpNorm fK ∞ μ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC.le)
              (Real.rpow_nonneg hs.le _)) lpNorm_nonneg
        _ = _ := by dsimp [J]; ring
    apply derivative_zero_of_increment overlap s (overlap_differentiableAt s hs)
      (J*A) (J*M) e₁ e₂ he₁ he₂
    intro t ht
    let τ := t.toNNReal
    have hτ : 0 < τ := Real.toNNReal_pos.mpr ht
    have he : (τ:ℝ) = t := Real.coe_toNNReal _ ht.le
    have hp := overlap_crossing_bound s hs τ hτ κ J hκ0 hJ hL
    have hb := hcross τ hτ
    rw [he] at hp hb
    have hj := hp.trans (mul_le_mul' le_rfl hb)
    rw [← ENNReal.ofReal_mul hJ, mul_add,← mul_assoc,← mul_assoc] at hj
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hj
  have hpos_const (t : ℝ) (ht : 0 < t) : overlap t = overlap 1 := by
    exact isOpen_Ioi.is_const_of_deriv_eq_zero
      (convex_Ioi (0:ℝ)).isPreconnected
      (fun s hs ↦ (overlap_differentiableAt s hs).differentiableWithinAt)
      (fun s hs ↦ hzero s hs) ht zero_lt_one
  have hT : Tendsto overlap atTop (𝓝 (overlap 1)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (hpos_const t ht).symm)
  have hz : overlap 1 = 0 := tendsto_nhds_unique hT overlap_vanishes
  have hR : Tendsto overlap (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hpos_const t ht).trans hz).symm)
  have hL := overlap_continuous.continuousAt (x := (0:ℝ))
  have h := tendsto_nhds_unique
    (hL.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)) hR
  rw [overlap_zero] at h
  exact one_ne_zero h

/-- The logarithmic resistance exponent is the largest exponent in the
intrinsic weak Bakry–Émery estimate for the canonical gasket heat. -/
theorem largest_exponent :
    IsGreatest {κ : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ f : Space → ℝ, MemLp f ∞ μ →
      ∀ x y : Space, |P t f x-P t f y| ≤
        C*(distance x y)^κ*t^(-(κ/walk))*lpNorm f ∞ μ}
      (Real.log (5/3) / Real.log 2) := by
  obtain ⟨he, hW⟩ := GasketSharpWeakBakryEmery.exact_exponent
  rw [← he]
  refine ⟨?_, fun κ hκ ↦ exponent_le κ hκ⟩
  rw [show -(walk-hausdorff)/walk = -((walk-hausdorff)/walk) by rw [neg_div]] at hW
  exact hW

end BCCK.GasketWeakBakryEmeryOptimality
