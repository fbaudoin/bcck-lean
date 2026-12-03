module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Bounded occupation exponential convergence from positive-time marginal errors -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace BCCK.BoundedOccupationLimit

theorem exp_sub_le (M a b : ℝ) (ha : a ≤ M) (hb : b ≤ M) :
    ‖Real.exp a-Real.exp b‖ ≤ Real.exp M*‖a-b‖ := by
  apply (convex_Iic M).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ Real.differentiable_exp.differentiableAt) ?_ hb ha
  intro x hx
  rw [Real.deriv_exp,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr hx

variable {T A I : Type*} [MeasurableSpace T] [MeasurableSpace A]
  (ν : Measure T) [IsFiniteMeasure ν] (Q : Measure A) [IsFiniteMeasure Q]
  (l : Filter I) [l.IsCountablyGenerated] (F : I → T × A → ℝ) (G : T × A → ℝ)
  (hf : ∀ᶠ i in l, Measurable (F i)) (hg : Measurable G)
  (M : ℝ)
  (hF : ∀ᶠ i in l, ∀ z, ‖F i z‖ ≤ M) (hG : ∀ z, ‖G z‖ ≤ M)

local notation "R" => fun (V : T × A → ℝ) a ↦ ∫ t, V (t,a) ∂ν
local notation "E" => fun (i : I) (z : T × A) ↦ ‖F i z-G z‖

omit [MeasurableSpace A] in
private theorem norm_average (V : T × A → ℝ) (hV : ∀ z, ‖V z‖ ≤ M) (a : A) :
    ‖R V a‖ ≤ M*ν.real univ :=
  norm_integral_le_of_norm_le_const (Eventually.of_forall (fun t ↦ hV (t,a)))

include hf hg hF hG in
/-- Convergence of all literal marginal absolute errors gives convergence of occupation errors. -/
theorem error (h : ∀ᵐ t ∂ν, Tendsto (fun i ↦ ∫ a, E i (t,a) ∂Q) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ a, ‖R (F i) a-R G a‖ ∂Q) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ ∫ t, ∫ a, E i (t,a) ∂Q ∂ν) l (𝓝 0) := by
    have he : Tendsto (fun i ↦ ∫ t, ∫ a, E i (t,a) ∂Q ∂ν) l
        (𝓝 (∫ _ : T, (0:ℝ) ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ : T ↦ (M+M)*Q.real univ)
      · filter_upwards [hf] with i hi
        exact ((hi.sub hg).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · filter_upwards [hF] with i hi
        apply Eventually.of_forall
        intro t
        apply norm_integral_le_of_norm_le_const
        exact Eventually.of_forall (fun a ↦ by
          simp only [norm_norm]
          exact (norm_sub_le _ _).trans (add_le_add (hi (t,a)) (hG (t,a))))
      · exact integrable_const _
      · exact h
    simpa only [integral_zero] using he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
  · filter_upwards [hf,hF] with i hfi hFi
    have hi : Integrable (E i) (ν.prod Q) := Integrable.of_bound
      (hfi.sub hg).norm.aestronglyMeasurable (M+M)
      (Eventually.of_forall (fun z ↦ by
        simp only [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hFi z) (hG z))))
    rw [integral_integral_swap hi]
    apply integral_mono_of_nonneg
      (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hi.integral_prod_right
    apply Eventually.of_forall
    intro a
    have hv (V : T × A → ℝ) (hV : Measurable V) (hb : ∀ z, ‖V z‖ ≤ M) :
        Integrable (fun t ↦ V (t,a)) ν :=
      Integrable.of_bound (hV.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        M (Eventually.of_forall (fun t ↦ hb (t,a)))
    change ‖R (F i) a-R G a‖ ≤ ∫ t, E i (t,a) ∂ν
    rw [← integral_sub (hv (F i) hfi hFi) (hv G hg hG)]
    exact norm_integral_le_integral_norm _

include hf hg hF hG in
/-- Arbitrary essentially bounded initial weights preserve convergence of the original tilt. -/
theorem expectation (w : A → ℝ) (hw : MemLp w ∞ Q) (β : ℝ)
    (h : ∀ᵐ t ∂ν, Tendsto (fun i ↦ ∫ a, E i (t,a) ∂Q) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ a, w a * Real.exp (β*R (F i) a) ∂Q) l
      (𝓝 (∫ a, w a * Real.exp (β*R G a) ∂Q)) := by
  let H := ‖β‖*(M*ν.real univ)
  let K := lpNorm w ∞ Q*Real.exp H*‖β‖
  have hu := (error ν Q l F G hf hg M hF hG h).const_mul K
  simp only [mul_zero] at hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun _ ↦ norm_nonneg _)
  · filter_upwards [hf,hF] with i hfi hi
    have hp (V : T × A → ℝ) (hb : ∀ z, ‖V z‖ ≤ M) (a : A) : β*R V a ≤ H := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs,norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_average ν M V hb a) (norm_nonneg β)
    have hme (V : T × A → ℝ) (hV : Measurable V) : Measurable (R V) :=
      (show Measurable (Function.uncurry (fun t a ↦ V (t,a))) from hV).stronglyMeasurable.integral_prod_left.measurable
    have hj (V : T × A → ℝ) (hV : Measurable V) (hb : ∀ z, ‖V z‖ ≤ M) :
        Integrable (fun a ↦ w a*Real.exp (β*R V a)) Q := by
      apply Integrable.of_bound
        (hw.aestronglyMeasurable.mul ((hme V hV).const_mul β).exp.aestronglyMeasurable)
        (lpNorm w ∞ Q*Real.exp H)
      filter_upwards [ae_le_lpNorm_exponent_top hw] with a ha
      change ‖w a*Real.exp (β*R V a)‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul ha (Real.exp_le_exp.mpr (hp V hb a)) (Real.exp_pos _).le lpNorm_nonneg
    have hd : Integrable (fun a ↦ ‖R (F i) a-R G a‖) Q :=
      Integrable.of_bound (((hme (F i) hfi).sub (hme G hg)).norm.aestronglyMeasurable)
        (M*ν.real univ+M*ν.real univ) (Eventually.of_forall (fun a ↦ by
          simp only [norm_norm]
          exact (norm_sub_le _ _).trans
            (add_le_add (norm_average ν M (F i) hi a) (norm_average ν M G hG a))))
    rw [← integral_sub (hj (F i) hfi hi) (hj G hg hG),← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ norm_nonneg _)) (hd.const_mul K) ?_)
    filter_upwards [ae_le_lpNorm_exponent_top hw] with a ha
    change ‖w a*Real.exp (β*R (F i) a)-w a*Real.exp (β*R G a)‖ ≤ _
    rw [← mul_sub,norm_mul]
    have hExp := exp_sub_le H _ _ (hp (F i) hi a) (hp G hG a)
    rw [← mul_sub,norm_mul] at hExp
    exact (mul_le_mul ha hExp (norm_nonneg _) lpNorm_nonneg).trans_eq (by dsimp only [K]; ring)
end BCCK.BoundedOccupationLimit
