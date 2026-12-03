module

public import PAM.L2Pairing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.MetricSpace.Contracting

/-! # The discounted original heat energy with a measurable obstacle -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DiscountedHeatObstacle
variable {Space : Type*} [MeasurableSpace Space] (μ : Measure Space)

variable (T : ℝ≥0 → (Lp ℝ (2 : ℝ≥0∞) μ) →L[ℝ] (Lp ℝ (2 : ℝ≥0∞) μ))

/-- The constraint on an original (L²) class is an almost-everywhere condition on the set. -/
def Feasible (U : Set Space) (v : (Lp ℝ (2 : ℝ≥0∞) μ)) : Prop := ∀ᵐ x ∂μ, x ∈ U → 1 ≤ v x

/-- The actual discounted heat residual. -/
def residual (h : ℝ≥0) (v : (Lp ℝ (2 : ℝ≥0∞) μ)) : (Lp ℝ (2 : ℝ≥0∞) μ) := v - Real.exp (-(h:ℝ)) • T h v

/-- The quadratic form of the one-step discounted heat operator. -/
def energy (h : ℝ≥0) (v : (Lp ℝ (2 : ℝ≥0∞) μ)) : ℝ := inner ℝ v (residual μ T h v)

private def step (h : ℝ≥0) (o v : (Lp ℝ (2 : ℝ≥0∞) μ)) : (Lp ℝ (2 : ℝ≥0∞) μ) :=
  o + Lp.posPart (Real.exp (-(h:ℝ)) • T h v - o)

private theorem step_ae (h : ℝ≥0) (o v : (Lp ℝ (2 : ℝ≥0∞) μ)) :
    (step μ T h o v : Space → ℝ) =ᵐ[μ] fun x ↦ max (o x) (Real.exp (-(h:ℝ)) * T h v x) := by
  let a := Real.exp (-(h:ℝ))
  filter_upwards [Lp.coeFn_add o (Lp.posPart (a • T h v - o)),
    Lp.coeFn_posPart (a • T h v - o), Lp.coeFn_sub (a • T h v) o,
    Lp.coeFn_smul a (T h v)] with x hadd hp hsub hsmul
  change (o + Lp.posPart (a • T h v - o)) x = max (o x) (a * T h v x)
  rw [hadd,Pi.add_apply,hp,hsub,Pi.sub_apply,hsmul,Pi.smul_apply,smul_eq_mul]
  rcases le_total (o x) (a*T h v x) with hb | hb
  · rw [max_eq_left (sub_nonneg.mpr hb),max_eq_right hb]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hb),max_eq_left hb,add_zero]

variable (hcon : ∀ h v, ‖T h v‖ ≤ ‖v‖)
  (hsym : ∀ h v w, inner ℝ (T h v) w = inner ℝ v (T h w))
  (hunit : ∀ h v, (∀ᵐ x ∂μ, v x ∈ Icc (0:ℝ) 1) → ∀ᵐ x ∂μ, T h v x ∈ Icc (0:ℝ) 1)

include hcon in
private theorem step_contraction (h : ℝ≥0) (hh : 0 < h) (o : (Lp ℝ (2 : ℝ≥0∞) μ)) :
    ContractingWith (Real.exp (-(h:ℝ))).toNNReal (step μ T h o) := by
  let a := Real.exp (-(h:ℝ))
  have ha : 0 < a := Real.exp_pos _
  have ha' : a < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (show 0 < (h:ℝ) from hh))
  have hcoe : (a.toNNReal : ℝ) = a := Real.coe_toNNReal a ha.le
  refine ⟨?_,LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  · exact_mod_cast (show (a.toNNReal:ℝ) < 1 by rw [hcoe]; exact ha')
  rw [dist_eq_norm,dist_eq_norm,hcoe]
  calc
    _ ≤ ‖a • (T h v - T h w)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [step_ae μ T h o v, step_ae μ T h o w,
        Lp.coeFn_sub (step μ T h o v) (step μ T h o w), Lp.coeFn_sub (T h v) (T h w),
        Lp.coeFn_smul a (T h v - T h w)] with x hv hw hd hs hm
      rw [hd,hm]
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rw [hv,hw,hs]
      simp only [Pi.sub_apply]
      rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_sub]
      exact (abs_max_sub_max_le_max _ _ _ _).trans_eq (by rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)])
    _ ≤ a * ‖v-w‖ := by
      rw [← map_sub,norm_smul,Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left (hcon h (v-w)) ha.le

include hunit in
private theorem step_mem_interval (h : ℝ≥0) (o v : (Lp ℝ (2 : ℝ≥0∞) μ))
    (ho : ∀ᵐ x ∂μ, o x ∈ Icc (0:ℝ) 1) (hv : ∀ᵐ x ∂μ, v x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ x ∂μ, step μ T h o v x ∈ Icc (0:ℝ) 1 := by
  filter_upwards [ho,hunit h v hv,step_ae μ T h o v] with x hx hy he
  rw [he]
  refine ⟨hx.1.trans (le_max_left _ _),max_le hx.2 ?_⟩
  calc
    _ ≤ 1 * T h v x := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.coe_nonneg)) hy.1
    _ ≤ 1 := by simpa only [one_mul] using hy.2

private theorem exists_indicator (U : Set Space) (hU : MeasurableSet U)
    (v : (Lp ℝ (2 : ℝ≥0∞) μ)) (hv : Feasible μ U v) :
    ∃ o : (Lp ℝ (2 : ℝ≥0∞) μ), (o : Space → ℝ) =ᵐ[μ] U.indicator (fun _ ↦ (1:ℝ)) := by
  let f : Space → ℝ := U.indicator (fun _ ↦ (1:ℝ))
  have hm : MemLp f 2 μ := by
    apply (Lp.memLp v).mono (measurable_const.indicator hU).aestronglyMeasurable
    filter_upwards [hv] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,norm_one,Real.norm_of_nonneg (zero_le_one.trans (hx h))]
      exact hx h
    · rw [indicator_of_notMem h,norm_zero]
      exact norm_nonneg _
  exact ⟨hm.toLp f,hm.coeFn_toLp⟩

include hcon in
/-- Discounted energy dominates the square of the original (L²) norm. -/
theorem coercive (h : ℝ≥0) (v : (Lp ℝ (2 : ℝ≥0∞) μ)) :
    (1-Real.exp (-(h:ℝ)))*‖v‖^2 ≤ energy μ T h v := by
  have hp := hcon h v
  have hin : inner ℝ v (T h v) ≤ ‖v‖^2 := by
    exact (real_inner_le_norm _ _).trans (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  unfold energy residual
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  nlinarith only [mul_le_mul_of_nonneg_left hin (Real.exp_pos (-(h:ℝ))).le]

include hsym in
private theorem polarization (h : ℝ≥0) (v w : (Lp ℝ (2 : ℝ≥0∞) μ)) :
    energy μ T h (v+w) = energy μ T h v + 2 * inner ℝ (residual μ T h v) w + energy μ T h w := by
  unfold energy residual
  rw [map_add,smul_add,show (v+w)-(Real.exp (-(h:ℝ)) • T h v+Real.exp (-(h:ℝ)) • T h w) =
    (v-Real.exp (-(h:ℝ)) • T h v)+(w-Real.exp (-(h:ℝ)) • T h w) by abel]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  have hs : inner ℝ (T h v) w = inner ℝ v (T h w) := hsym h v w
  rw [real_inner_comm (T h v) w,hs,real_inner_comm v w]
  ring

private theorem ae_mem_of_tendsto (s : Set ℝ) (hs : IsClosed s) (f : ℕ → (Lp ℝ (2 : ℝ≥0∞) μ)) (g : (Lp ℝ (2 : ℝ≥0∞) μ))
    (ht : Tendsto f atTop (𝓝 g)) (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ s) :
    ∀ᵐ x ∂μ, g x ∈ s := by
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hk,ae_all_iff.mpr hf] with x hx hfx
  exact hs.mem_of_tendsto hx (Eventually.of_forall fun n ↦ hfx (k n))

include hcon hsym hunit in
/-- The unique discounted heat energy minimizer is feasible, bounded by one,
and excessive for the actual discounted heat transition. -/
theorem exists_minimizer (h : ℝ≥0) (hh : 0 < h) (U : Set Space) (hU : MeasurableSet U)
    (test : (Lp ℝ (2 : ℝ≥0∞) μ)) (htest : Feasible μ U test) :
    ∃ g : (Lp ℝ (2 : ℝ≥0∞) μ), Feasible μ U g ∧ (∀ᵐ x ∂μ, g x ∈ Icc (0:ℝ) 1) ∧
      (∀ᵐ x ∂μ, Real.exp (-(h:ℝ))*T h g x ≤ g x) ∧
      (∀ v : (Lp ℝ (2 : ℝ≥0∞) μ), Feasible μ U v →
        energy μ T h g + (1-Real.exp (-(h:ℝ)))*‖v-g‖^2 ≤ energy μ T h v) ∧
      ‖g‖^2 ≤ energy μ T h test/(1-Real.exp (-(h:ℝ))) := by
  obtain ⟨o,ho⟩ := exists_indicator μ U hU test htest
  have hoc : ∀ᵐ x ∂μ, o x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ho] with x hx
    by_cases hxU : x ∈ U
    · rw [hx,indicator_of_mem hxU]
      exact ⟨zero_le_one,le_rfl⟩
    · rw [hx,indicator_of_notMem hxU]
      exact ⟨le_rfl,zero_le_one⟩
  let F := step μ T h o
  have hF := step_contraction μ T hcon h hh o
  let g := ContractingWith.fixedPoint F hF
  have hg : F g = g := hF.fixedPoint_isFixedPt
  have he : (g : Space → ℝ) =ᵐ[μ] fun x ↦ max (o x) (Real.exp (-(h:ℝ)) * T h g x) := by
    have hi := step_ae μ T h o g
    change (F g : Space → ℝ) =ᵐ[μ] _ at hi
    rwa [hg] at hi
  have h0 : ∀ᵐ x ∂μ, (0 : (Lp ℝ (2 : ℝ≥0∞) μ)) x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [Lp.coeFn_zero ℝ (2:ℝ≥0∞) μ] with x hx
    rw [hx]
    exact ⟨le_rfl,zero_le_one⟩
  have hit : ∀ n : ℕ, ∀ᵐ x ∂μ, (F^[n] (0:(Lp ℝ (2 : ℝ≥0∞) μ))) x ∈ Icc (0:ℝ) 1 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_mem_interval μ T hunit h o _ hoc ih
  have hgunit : ∀ᵐ x ∂μ, g x ∈ Icc (0:ℝ) 1 :=
    ae_mem_of_tendsto μ _ isClosed_Icc _ _ (hF.tendsto_iterate_fixedPoint 0) hit
  have hpos := (hunit h g hgunit).mono (fun x hb ↦ hb.1)
  have hgU : Feasible μ U g := by
    filter_upwards [ho,he] with x hx he hxU
    rw [he, hx, indicator_of_mem hxU]
    exact le_max_left _ _
  have hmin (v : (Lp ℝ (2 : ℝ≥0∞) μ)) (hv : Feasible μ U v) :
      energy μ T h g + (1-Real.exp (-(h:ℝ)))*‖v-g‖^2 ≤ energy μ T h v := by
    have hv' : 0 ≤ inner ℝ (residual μ T h g) (v-g) := by
      rw [PAM.L2Pairing.inner_eq_integral_mul]
      apply integral_nonneg_of_ae
      let a := Real.exp (-(h:ℝ))
      filter_upwards [ho,he,hpos,hv,Lp.coeFn_sub g (a • T h g),
        Lp.coeFn_smul a (T h g),Lp.coeFn_sub v g] with x hx hhx hPx hvx hres hsmul hdiff
      change 0 ≤ ((g-a • T h g) x)*((v-g) x)
      rw [hres,hdiff]
      simp only [Pi.sub_apply]
      rw [hsmul]
      simp only [Pi.smul_apply,smul_eq_mul]
      by_cases hcase : o x ≤ a * T h g x
      · rw [hhx,max_eq_right hcase,sub_self,zero_mul]
      · have ho0 : 0 ≤ a * T h g x := mul_nonneg (Real.exp_pos _).le hPx
        have hxU : x ∈ U := by
          by_contra hn
          exact hcase ((show o x = 0 by rw [hx,indicator_of_notMem hn]) ▸ ho0)
        have ho1 : o x = 1 := by rw [hx,indicator_of_mem hxU]
        have hg1 : g x = 1 := (hhx.trans (max_eq_left (le_of_not_ge hcase))).trans ho1
        rw [hg1]
        exact mul_nonneg (sub_nonneg.mpr (by simpa only [ho1] using (le_of_not_ge hcase)))
          (sub_nonneg.mpr (hvx hxU))
    have hp := polarization μ T hsym h g (v-g)
    rw [add_sub_cancel g v] at hp
    linarith only [hp,hv',coercive μ T hcon h (v-g)]
  refine ⟨g,hgU,hgunit,he.mono (fun x hx ↦ hx ▸ le_max_right _ _),hmin,?_⟩
  have hc : 0 < 1-Real.exp (-(h:ℝ)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (show 0 < (h:ℝ) from hh)))
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  exact (coercive μ T hcon h g).trans (by simpa using hmin test htest |>.trans' (le_add_of_nonneg_right (by positivity)))

end BCCK.DiscountedHeatObstacle
