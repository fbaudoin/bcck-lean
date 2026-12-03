module
public import PAM.L2Pairing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Genuine form evaluation from local oscillation and ball mass -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
noncomputable section
namespace BCCK.ClosedFormEvaluation

variable {X V : Type*} [MeasurableSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (a : X → V →ₗ[ℝ] ℝ)
  (hae : ∀ u, (j u : X → ℝ) =ᵐ[μ] fun x ↦ a x u)

include hae in
/-- The exact ball averaging bound retains the L² term and the oscillation separately. -/
theorem bound_on_set (x : X) (u : V) (B : Set X) (hB : MeasurableSet B)
    (hpos : μ B ≠ 0) (hfin : μ B ≠ ∞) (o : ℝ)
    (hosc : ∀ y ∈ B, |a x u - a y u| ≤ o) :
    |a x u| ≤ ‖j u‖ / Real.sqrt (μ.real B) + o := by
  have hm : 0 < μ.real B := ENNReal.toReal_pos hpos hfin
  have hroot : 0 < Real.sqrt (μ.real B) := Real.sqrt_pos.mpr hm
  let d := max (|a x u| - o) 0
  have hd : 0 ≤ d := le_max_right _ _
  have hf (y : X) (hy : y ∈ B) : d ≤ |a y u| := by
    apply max_le _ (abs_nonneg _)
    have ht : |a x u| ≤ |a x u - a y u| + |a y u| := by
      simpa only [sub_add_cancel] using abs_add_le (a x u - a y u) (a y u)
    linarith [hosc y hy]
  have hsq : (fun _ : X ↦ d^2) ≤ᵐ[μ.restrict B] (fun y ↦ j u y * j u y) := by
    apply (ae_restrict_iff' hB).mpr
    filter_upwards [hae u] with y hy hyB
    change j u y = a y u at hy
    have h := (sq_le_sq₀ hd (abs_nonneg _)).mpr (hf y hyB)
    rw [sq_abs] at h
    simpa only [hy, pow_two] using h
  have hint := PAM.L2Pairing.integrable_mul (j u) (j u)
  have hc : IntegrableOn (fun _ : X ↦ d^2) B μ := integrableOn_const hfin
  have hI := setIntegral_mono_ae_restrict hc hint.integrableOn hsq
  rw [setIntegral_const, smul_eq_mul] at hI
  have hI' := integral_mono_measure (Measure.restrict_le_self (μ := μ) (s := B))
    (Eventually.of_forall fun y ↦ mul_self_nonneg (j u y)) hint
  have he := hI.trans hI'
  rw [← PAM.L2Pairing.inner_eq_integral_mul, real_inner_self_eq_norm_sq] at he
  have hprod : Real.sqrt (μ.real B) * d ≤ ‖j u‖ := by
    apply (sq_le_sq₀ (mul_nonneg hroot.le hd) (norm_nonneg _)).mp
    rwa [mul_pow, Real.sq_sqrt hm.le]
  have hh : d ≤ ‖j u‖ / Real.sqrt (μ.real B) :=
    (le_div_iff₀ hroot).mpr (by simpa only [mul_comm] using hprod)
  have hb : |a x u| - o ≤ d := le_max_left _ _
  linarith

variable (B : X → Set X) (b : X → ℝ)
  (hB : ∀ x, MeasurableSet (B x)) (hpos : ∀ x, μ (B x) ≠ 0)
  (hfin : ∀ x, μ (B x) ≠ ∞)
  (hosc : ∀ x y, y ∈ B x → ∀ u, |a x u - a y u| ≤ b x * ‖u‖)

include hae hB hpos hfin hosc in
theorem bound (x : X) (u : V) :
    ‖a x u‖ ≤ (‖j‖ / Real.sqrt (μ.real (B x)) + b x) * ‖u‖ := by
  rw [Real.norm_eq_abs]
  refine (bound_on_set μ j a hae x u (B x) (hB x) (hpos x) (hfin x) _
    (fun y hy ↦ hosc x y hy u)).trans ?_
  have hr : 0 ≤ Real.sqrt (μ.real (B x)) := Real.sqrt_nonneg _
  have hJ := div_le_div_of_nonneg_right (j.le_opNorm u) hr
  rw [add_mul, div_mul_eq_mul_div₀]
  exact add_le_add hJ le_rfl

/-- Actual evaluation on the form as a continuous linear functional. -/
def evaluation (x : X) : V →L[ℝ] ℝ :=
  (a x).mkContinuous (‖j‖ / Real.sqrt (μ.real (B x)) + b x)
    (bound μ j a hae B b hB hpos hfin hosc x)

theorem evaluation_apply (x : X) (u : V) :
    evaluation μ j a hae B b hB hpos hfin hosc x u = a x u := rfl

variable [PseudoMetricSpace X]
  (ω : X → X → ℝ) (hω : ∀ x y, 0 ≤ ω x y)
  (hω0 : ∀ x, ω x x = 0) (hωc : ∀ x, ContinuousAt (ω x) x)
  (hpair : ∀ x y u, |a x u - a y u| ≤ ω x y * ‖u‖)

include hω hpair in
omit [PseudoMetricSpace X] in
theorem norm_evaluation_sub_le (x y : X) :
    ‖evaluation μ j a hae B b hB hpos hfin hosc x -
      evaluation μ j a hae B b hB hpos hfin hosc y‖ ≤ ω x y := by
  apply ContinuousLinearMap.opNorm_le_bound _ (hω x y)
  intro u
  rw [sub_apply, evaluation_apply, evaluation_apply, Real.norm_eq_abs]
  exact hpair x y u

include hω hω0 hωc hpair in
theorem continuous_evaluation : Continuous (evaluation μ j a hae B b hB hpos hfin hosc) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hωc x) ε hε
  refine ⟨δ,hδ,fun y hy ↦ ?_⟩
  have hlt := hnear hy
  rw [hω0, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hω x y)] at hlt
  rw [dist_comm, dist_eq_norm]
  exact (norm_evaluation_sub_le μ j a hae B b hB hpos hfin hosc ω hω hpair x y).trans_lt hlt

section LocalContinuity

variable [TopologicalSpace X]

omit [PseudoMetricSpace X] in
/-- Shrinking neighborhoods with uniform oscillation also suffice for operator-norm continuity. -/
theorem continuous_evaluation_of_eventually
    (h : ∀ x : X, ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ u, |a x u - a y u| ≤ ε * ‖u‖) :
    Continuous (evaluation μ j a hae B b hB hpos hfin hosc) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [h x (ε/2) (half_pos hε)] with y hy
  rw [dist_comm, dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  intro u
  rw [sub_apply, evaluation_apply, evaluation_apply, Real.norm_eq_abs]
  exact hy u

end LocalContinuity

end BCCK.ClosedFormEvaluation
