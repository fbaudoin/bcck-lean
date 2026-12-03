module
public import BCCK.AssociatedFormContraction

/-! # Strong continuity at zero in the original form norm -/

@[expose] public section
open Set Filter
open scoped NNReal Topology
noncomputable section

namespace BCCK.AssociatedFormContinuity
open AssociatedFormContraction

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : Function.Injective j)
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
  (hassoc : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
    ClosedFormAssociation.WeakGraph j f a)

local notation "B" => action j hj T hc hcon hsym hadd hzero hassoc

theorem zero (u : V) : B 0 u = u := by
  apply hj
  rw [ambient_action,hzero,ContinuousLinearMap.id_apply]

theorem strong_inner (u v : V) :
    Tendsto (fun t : ℝ≥0 ↦ inner ℝ (B t u-u) v) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(4*(‖u‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨w,hw,hwv⟩ := Metric.dense_iff.mp (ClosedFormAssociation.denseRange_adjoint j hj)
    v δ hδ
  obtain ⟨f,rfl⟩ := hwv
  change dist (j.adjoint f) v < δ at hw
  rw [dist_comm,dist_eq_norm] at hw
  have hc' : Tendsto (fun t : ℝ≥0 ↦ inner ℝ (T t (j u)-j u) f) (𝓝 0) (𝓝 0) := by
    have ht := ((hc (j u)).sub (continuous_const (y := j u))).inner (𝕜 := ℝ) (continuous_const (y := f))
    have ht' := ht.continuousAt (x := (0:ℝ≥0))
    change Tendsto (fun t : ℝ≥0 ↦ inner ℝ (T t (j u)-j u) f) (𝓝 0)
      (𝓝 (inner ℝ (T 0 (j u)-j u) f)) at ht'
    rwa [hzero,ContinuousLinearMap.id_apply,sub_self,inner_zero_left] at ht'
  have hsmall := Metric.tendsto_nhds.mp hc' (ε/2) (half_pos hε)
  filter_upwards [hsmall] with t ht
  rw [Real.dist_eq,sub_zero] at ht
  have hnorm : ‖B t u-u‖ ≤ 2*‖u‖ := by
    have h := (norm_sub_le (B t u) u).trans
      (add_le_add (norm_action j hj T hc hcon hsym hadd hzero hassoc t u) le_rfl)
    linarith
  have herr : |inner ℝ (B t u-u) (v-j.adjoint f)| ≤ ε/2 := by
    calc
      _ ≤ ‖B t u-u‖ * ‖v-j.adjoint f‖ := abs_real_inner_le_norm _ _
      _ ≤ (2*‖u‖)*δ := mul_le_mul hnorm hw.le (norm_nonneg _) (by positivity)
      _ ≤ ε/2 := by
        dsimp [δ]
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        nlinarith
  have he : inner ℝ (B t u-u) (j.adjoint f) = inner ℝ (T t (j u)-j u) f := by
    rw [ContinuousLinearMap.adjoint_inner_right,map_sub,ambient_action]
  have hsplit : inner ℝ (B t u-u) v =
      inner ℝ (B t u-u) (v-j.adjoint f) + inner ℝ (T t (j u)-j u) f := by
    rw [← he,← inner_add_right,sub_add_cancel]
  rw [Real.dist_eq,sub_zero,hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem square_error (t : ℝ≥0) (u : V) :
    ‖B t u-u‖^2 ≤ 2*|inner ℝ (B t u-u) u| := by
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_action j hj T hc hcon hsym hadd hzero hassoc t u)
  have hd : ‖B t u-u‖^2 =
      ‖B t u‖^2 - 2 * inner ℝ (B t u) u + ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq (B t u-u)]
    simp only [inner_sub_left, inner_sub_right,real_inner_comm u (B t u),
      real_inner_self_eq_norm_sq]
    ring
  rw [hd]
  have hb : -inner ℝ (B t u-u) u ≤ |inner ℝ (B t u-u) u| := neg_le_abs _
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hb ⊢
  linarith

/-- Every actual form vector converges to its initial value in the form norm. -/
theorem strong_at_zero (u : V) : Tendsto (fun t : ℝ≥0 ↦ B t u) (𝓝 0) (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have H := Metric.tendsto_nhds.mp (strong_inner j hj T hc hcon hsym hadd hzero hassoc u u)
    (ε^2/2) (by positivity)
  filter_upwards [H] with t ht
  rw [Real.dist_eq,sub_zero] at ht
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  exact (square_error j hj T hc hcon hsym hadd hzero hassoc t u).trans_lt (by linarith)

end BCCK.AssociatedFormContinuity
