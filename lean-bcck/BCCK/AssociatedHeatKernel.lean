module
public import BCCK.ClosedFormEvaluation
public import BCCK.ClosedFormHeatKernel
public import BCCK.ClosedFormHeatSmoothing

/-! # Kernel of the genuinely associated closed-form semigroup -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.AssociatedHeatKernel

variable {X V : Type*} [MeasurableSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective j)
  (T : ℝ≥0 → (Lp ℝ 2 μ) →L[ℝ] (Lp ℝ 2 μ))
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ))
  (hassoc : ∀ f a : Lp ℝ 2 μ, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
    ClosedFormAssociation.WeakGraph j f a)
  (a : X → V →ₗ[ℝ] ℝ)
  (hae : ∀ u, (j u : X → ℝ) =ᵐ[μ] fun x ↦ a x u)
  (B₀ : X → Set X) (b₀ : X → ℝ)
  (hB₀ : ∀ x, MeasurableSet (B₀ x)) (hpos₀ : ∀ x, μ (B₀ x) ≠ 0)
  (hfin₀ : ∀ x, μ (B₀ x) ≠ ∞)
  (hosc₀ : ∀ x y, y ∈ B₀ x → ∀ u, |a x u - a y u| ≤ b₀ x * ‖u‖)

/-- The actual closed-form semigroup kernel with prescribed real time. -/
abbrev kernel : ℝ → X → X → ℝ :=
  ClosedFormHeatKernel.realKernel μ
    (ClosedFormEvaluation.evaluation μ j a hae B₀ b₀ hB₀ hpos₀ hfin₀ hosc₀)
    (ClosedFormHeatSmoothing.lift T hc hcon hsym hadd hzero j hj hassoc)

include hae in
private theorem eval_lift_bound (t : ℝ≥0) (ht : 0 < t) (x : X) (f : Lp ℝ 2 μ)
    (B : Set X) (hB : MeasurableSet B) (hpos : μ B ≠ 0) (hfin : μ B ≠ ∞)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (hosc : ∀ y ∈ B, ∀ u, |a x u - a y u| ≤ σ * Real.sqrt (ClosedFormAssociation.energy j u u)) :
    |a x (ClosedFormHeatSmoothing.lift T hc hcon hsym hadd hzero j hj hassoc t ht f)| ≤
      (1 / Real.sqrt (μ.real B) + σ / Real.sqrt (2 * (t : ℝ))) * ‖f‖ := by
  let u := ClosedFormHeatSmoothing.lift T hc hcon hsym hadd hzero j hj hassoc t ht f
  have hjf : j u = T t f := DFunLike.congr_fun
    (ClosedFormHeatSmoothing.comp_lift T hc hcon hsym hadd hzero j hj hassoc t ht) f
  have hroot := Real.sqrt_le_sqrt
    (ClosedFormHeatSmoothing.energy_lift_le T hc hcon hsym hadd hzero j hj hassoc t ht f)
  rw [Real.sqrt_div (sq_nonneg ‖f‖), Real.sqrt_sq (norm_nonneg _)] at hroot
  refine (ClosedFormEvaluation.bound_on_set μ j a hae x u B hB hpos hfin _
    (fun y hy ↦ hosc y hy u)).trans ?_
  rw [hjf]
  have hL := div_le_div_of_nonneg_right (hcon t f) (Real.sqrt_nonneg (μ.real B))
  have hR := mul_le_mul_of_nonneg_left hroot hσ
  convert add_le_add hL hR using 1
  ring

/-- A pointwise absolute heat-kernel bound with separate local ball data at each endpoint. -/
theorem kernel_abs_le (t : ℝ) (ht : 0 < t) (x y : X)
    (B : X → Set X) (hB : ∀ x, MeasurableSet (B x)) (hpos : ∀ x, μ (B x) ≠ 0)
    (hfin : ∀ x, μ (B x) ≠ ∞) (σ : X → ℝ) (hσ : ∀ x, 0 ≤ σ x)
    (hosc : ∀ x y, y ∈ B x → ∀ u, |a x u - a y u| ≤
      σ x * Real.sqrt (ClosedFormAssociation.energy j u u)) :
    |kernel μ j hj T hc hcon hsym hadd hzero hassoc a hae B₀ b₀ hB₀ hpos₀ hfin₀ hosc₀ t x y| ≤
      (1 / Real.sqrt (μ.real (B x)) + σ x / Real.sqrt t) *
      (1 / Real.sqrt (μ.real (B y)) + σ y / Real.sqrt t) := by
  unfold kernel
  rw [ClosedFormHeatKernel.realKernel_pos _ _ _ ht]
  have htr : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hEval (z : X) (f : Lp ℝ 2 μ) :=
    eval_lift_bound μ j hj T hc hcon hsym hadd hzero hassoc a hae
      (t.toNNReal/2) (by positivity) z f (B z) (hB z) (hpos z) (hfin z) (σ z) (hσ z) (hosc z)
  have htime : 2 * ((t.toNNReal/2 : ℝ≥0) : ℝ) = t := by
    rw [NNReal.coe_div, NNReal.coe_two, Real.coe_toNNReal _ ht.le]
    ring
  have hcoef (z : X) : 0 ≤ 1 / Real.sqrt (μ.real (B z)) + σ z / Real.sqrt t :=
    add_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      (div_nonneg (hσ z) (Real.sqrt_nonneg _))
  apply ClosedFormHeatKernel.kernel_abs_le_of_bound _ _ _ _ htr _ _ _ _ (hcoef x) (hcoef y)
  · intro f
    rw [ClosedFormEvaluation.evaluation_apply]
    simpa only [htime] using hEval x f
  · intro f
    rw [ClosedFormEvaluation.evaluation_apply]
    simpa only [htime] using hEval y f

end BCCK.AssociatedHeatKernel
