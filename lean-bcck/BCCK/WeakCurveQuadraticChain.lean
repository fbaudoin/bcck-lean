module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Real.Sqrt

/-! # Quadratic remainder estimates along weakly differentiable Hilbert curves -/

@[expose] public section
open Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace BCCK.WeakCurveQuadraticChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem inner_slope (f : ℝ → E) (b : E) (t q : ℝ) :
    inner ℝ (slope f t q) b = slope (fun s ↦ inner ℝ (f s) b) t q := by
  rw [slope_def_module,slope_def_field,real_inner_smul_left,inner_sub_left,div_eq_inv_mul]

private theorem slope_bound (f : ℝ → E) (a : E) (I : Set ℝ) (t : ℝ)
    (hf : ∀ b, HasDerivWithinAt (fun q ↦ inner ℝ (f q) b) (inner ℝ a b) I t)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝[I \ {t}] t)) :
    ∃ M ≥ 0, ∀ n, ‖slope f t (q n)‖ ≤ M := by
  obtain ⟨M,hM⟩ := banach_steinhaus
    (g := fun n ↦ innerSL ℝ (slope f t (q n))) (fun b ↦ by
      have hd := ((hasDerivWithinAt_iff_tendsto_slope.mp (hf b)).comp hq)
      obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
        (Metric.isBounded_range_of_tendsto _ hd)
      refine ⟨C,fun n ↦ ?_⟩
      simpa only [innerSL_apply_apply,inner_slope,Function.comp_apply] using hC _ ⟨n,rfl⟩)
  refine ⟨max 0 M,le_max_left _ _,fun n ↦ ?_⟩
  rw [← innerSL_apply_norm (𝕜 := ℝ)]
  exact (hM n).trans (le_max_right _ _)

/-- A quadratic remainder transports the genuine weak time derivative to
the derivative of a scalar energy. Uniform boundedness is applied to the
original Hilbert difference quotients along every convergent real sequence. -/
theorem hasDerivWithinAt (f : ℝ → E) (a : E) (I : Set ℝ) (t : ℝ)
    (hf : ∀ b, HasDerivWithinAt (fun q ↦ inner ℝ (f q) b) (inner ℝ a b) I t)
    (F : E → ℝ) (b : E) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ y, |F y - F (f t) - inner ℝ (y-f t) b| ≤ K * ‖y-f t‖^2) :
    HasDerivWithinAt (F ∘ f) (inner ℝ a b) I t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]
  intro q hq
  obtain ⟨M,hM,hB⟩ := slope_bound f a I t hf q hq
  let L := slope (fun s ↦ inner ℝ (f s) b) t ∘ q
  let G := slope (F ∘ f) t ∘ q
  have hL : Tendsto L atTop (𝓝 (inner ℝ a b)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hf b)).comp hq
  have hq' := hq.mono_right nhdsWithin_le_nhds
  have hS : Tendsto (fun n ↦ K*M^2*|q n-t|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using
      ((hq'.sub (tendsto_const_nhds (x := t))).abs.const_mul (K*M^2))
  have hE : ∀ n, |G n - L n| ≤ K*M^2*|q n-t| := by
    intro n
    rcases eq_or_ne (q n) t with he|he
    · simp [G,L,he]
    have ht : q n-t ≠ 0 := sub_ne_zero.mpr he
    have hn : ‖f (q n)-f t‖ ≤ M*|q n-t| := by
      have h := hB n
      rw [slope_def_module,norm_smul,Real.norm_eq_abs,abs_inv,
        inv_mul_eq_div] at h
      exact (div_le_iff₀ (abs_pos.mpr ht)).mp h
    calc
      |G n - L n| = |F (f (q n)) - F (f t) - inner ℝ (f (q n)-f t) b| / |q n-t| := by
        dsimp only [G,L,Function.comp_apply]
        simp only [slope_def_field,Function.comp_apply,← sub_div,inner_sub_left,abs_div]
      _ ≤ K * ‖f (q n)-f t‖^2 / |q n-t| :=
        div_le_div_of_nonneg_right (hF _) (abs_nonneg _)
      _ ≤ K*M^2*|q n-t| := by
        apply (div_le_iff₀ (abs_pos.mpr ht)).mpr
        calc
          K * ‖f (q n)-f t‖^2 ≤ K * (M*|q n-t|)^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) hK
          _ = _ := by ring
  have hZ : Tendsto (fun n ↦ G n-L n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _) hE hS
  simpa only [zero_add,sub_add_cancel] using hZ.add hL

/-- A weakly differentiable curve is strongly continuous at the same point.
The squared distance has zero first-order term there. -/
theorem continuousWithinAt (f : ℝ → E) (a : E) (I : Set ℝ) (t : ℝ)
    (hf : ∀ b, HasDerivWithinAt (fun q ↦ inner ℝ (f q) b) (inner ℝ a b) I t) :
    ContinuousWithinAt f I t := by
  have hd := hasDerivWithinAt f a I t hf (fun z ↦ ‖z-f t‖^2) 0 1 zero_le_one (by simp)
  have hc := hd.continuousWithinAt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm : Tendsto (fun q ↦ Real.sqrt (‖f q-f t‖^2)) (𝓝[I] t) (𝓝 (Real.sqrt 0)) := by
    apply Real.continuous_sqrt.continuousAt.tendsto.comp
    simpa only [ContinuousWithinAt, Function.comp_def,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using hc
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using hnorm

end BCCK.WeakCurveQuadraticChain
