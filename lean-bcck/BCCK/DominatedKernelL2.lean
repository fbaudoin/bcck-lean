module

public import BCCK.SubprobabilityL2
public import BCCK.HeatL2Operator
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Genuine L² contractions from kernels dominated by the original heat rows

The actual finite kernel has mass at most one and is dominated by the unchanged
bounded original heat rows. Row integrability, quotient-compatible linearity,
and the L² contraction are derived. Only the ORIGINAL heat kernel is symmetric;
no symmetry, L² operator or square-integral bound is supplied for the dominated
kernel. The ambient spatial measure may be infinite.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.DominatedKernelL2
variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) (K : X → X → ℝ) (κ : Kernel X X) [IsFiniteKernel κ]
  (bound : ℝ) (hupper : ∀ x y, K x y ≤ bound)
  (hdom : ∀ x, κ x ≤ HeatL2Operator.rowMeasure μ K x)
  (hκmass : ∀ x, κ x univ ≤ 1)

include hupper hdom in
omit [IsFiniteKernel κ] in
theorem memLp_row {f : X → ℝ} (hf : MemLp f 2 μ) (x : X) : MemLp f 2 (κ x) :=
  MemLp.mono_measure (hdom x) (HeatL2Operator.memLp_rowMeasure μ K bound hupper hf x)

include hupper hdom in
theorem integrable_row {f : X → ℝ} (hf : MemLp f 2 μ) (x : X) : Integrable f (κ x) :=
  (memLp_row μ K κ bound hupper hdom hf x).integrable (by norm_num)

def action (f : Lp ℝ 2 μ) (x : X) : ℝ := ∫ y, f y ∂κ x

omit [IsFiniteKernel κ] in
theorem measurable_action (f : Lp ℝ 2 μ) : Measurable (action μ κ f) :=
  (Lp.stronglyMeasurable f).integral_kernel.measurable

include hupper hdom hκmass in
theorem action_sq_le (f : Lp ℝ 2 μ) (x : X) :
    action μ κ f x ^ 2 ≤ ∫ y, f y ^ 2 ∂κ x :=
  SubprobabilityL2.sq_integral_le (κ x) (hκmass x)
    (memLp_row μ K κ bound hupper hdom (Lp.memLp f) x)

variable (hK : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
  (hmass : ∀ x, (∫ y, K x y ∂μ) = 1)

include hupper hdom hκmass hK hn in
theorem action_sq_le_heat (f : Lp ℝ 2 μ) (x : X) :
    action μ κ f x ^ 2 ≤ ∫ y, K x y * f y ^ 2 ∂μ := by
  calc
    _ ≤ ∫ y, f y ^ 2 ∂κ x := action_sq_le μ K κ bound hupper hdom hκmass f x
    _ ≤ ∫ y, f y ^ 2 ∂HeatL2Operator.rowMeasure μ K x :=
      integral_mono_measure (hdom x) (Eventually.of_forall (fun _ ↦ sq_nonneg _))
        (HeatL2Operator.memLp_rowMeasure μ K bound hupper (Lp.memLp f) x).integrable_sq
    _ = _ := HeatL2Operator.integral_rowMeasure μ K hK hn _ x

variable [SFinite μ] (hsym : ∀ x y, K x y = K y x)

include hupper hdom hκmass hK hn hmass hsym in
theorem memLp_action (f : Lp ℝ 2 μ) : MemLp (action μ κ f) 2 μ := by
  have hm := (measurable_action μ κ f).aestronglyMeasurable (μ := μ)
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (HeatL2Operator.integrable_square_kernel μ K hK hn hmass hsym f).integral_prod_left.mono'
    (hm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact action_sq_le_heat μ K κ bound hupper hdom hκmass hK hn f x

include hdom in
omit hK hn hmass bound hupper hsym [SFinite μ] [IsFiniteKernel κ] in
theorem row_absolutelyContinuous (x : X) : κ x ≪ μ :=
  (Measure.absolutelyContinuous_of_le (hdom x)).trans
    (withDensity_absolutelyContinuous μ (fun y ↦ ENNReal.ofReal (K x y)))

include hupper hdom in
omit hK hn hmass hsym [SFinite μ] in
theorem action_add (f g : Lp ℝ 2 μ) : action μ κ (f + g) = action μ κ f + action μ κ g := by
  funext x
  calc
    _ = ∫ y, f y + g y ∂κ x := by
      apply integral_congr_ae
      filter_upwards [(row_absolutelyContinuous μ K κ hdom x).ae_eq (Lp.coeFn_add f g)] with y hy
      exact hy
    _ = _ := integral_add (integrable_row μ K κ bound hupper hdom (Lp.memLp f) x)
      (integrable_row μ K κ bound hupper hdom (Lp.memLp g) x)

include hdom in
omit hK hn hmass bound hupper hsym [SFinite μ] [IsFiniteKernel κ] in
theorem action_smul (a : ℝ) (f : Lp ℝ 2 μ) : action μ κ (a • f) = a • action μ κ f := by
  funext x
  calc
    _ = ∫ y, a * f y ∂κ x := by
      apply integral_congr_ae
      filter_upwards [(row_absolutelyContinuous μ K κ hdom x).ae_eq (Lp.coeFn_smul a f)] with y hy
      exact hy
    _ = _ := integral_const_mul a _

def linearMap : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_action μ K κ bound hupper hdom hκmass hK hn hmass hsym f).toLp (action μ κ f)
  map_add' f g := by
    rw [← MemLp.toLp_add (memLp_action μ K κ bound hupper hdom hκmass hK hn hmass hsym f)
      (memLp_action μ K κ bound hupper hdom hκmass hK hn hmass hsym g)]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (congrFun (action_add μ K κ bound hupper hdom f g))
  map_smul' a f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul a
      (memLp_action μ K κ bound hupper hdom hκmass hK hn hmass hsym f)]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (congrFun (action_smul μ K κ hdom a f))

theorem linearMap_ae (f : Lp ℝ 2 μ) :
    (linearMap μ K κ bound hupper hdom hκmass hK hn hmass hsym f : X → ℝ) =ᵐ[μ]
      action μ κ f :=
  (memLp_action μ K κ bound hupper hdom hκmass hK hn hmass hsym f).coeFn_toLp

theorem norm_linearMap_le (f : Lp ℝ 2 μ) :
    ‖linearMap μ K κ bound hupper hdom hκmass hK hn hmass hsym f‖ ≤ ‖f‖ := by
  have hnmap : ‖linearMap μ K κ bound hupper hdom hκmass hK hn hmass hsym f‖ ^ 2 =
      ∫ x, action μ κ f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [linearMap_ae μ K κ bound hupper hdom hκmass hK hn hmass hsym f] with x hx
    rw [hx, pow_two]
  have hnf : ‖f‖ ^ 2 = ∫ y, f y ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y ↦ by
      change f y * f y = f y ^ 2
      rw [pow_two])
  have hsq : ‖linearMap μ K κ bound hupper hdom hκmass hK hn hmass hsym f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [hnmap, hnf, ← HeatL2Operator.integral_square_action μ K hK hn hmass hsym f]
    apply integral_mono_ae
      (memLp_action μ K κ bound hupper hdom hκmass hK hn hmass hsym f).integrable_sq
      (HeatL2Operator.integrable_square_kernel μ K hK hn hmass hsym f).integral_prod_left
    exact Eventually.of_forall (action_sq_le_heat μ K κ bound hupper hdom hκmass hK hn f)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

def operator : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (linearMap μ K κ bound hupper hdom hκmass hK hn hmass hsym).mkContinuous 1
    (fun f ↦ by simpa only [one_mul] using
      norm_linearMap_le μ K κ bound hupper hdom hκmass hK hn hmass hsym f)

theorem operator_ae (f : Lp ℝ 2 μ) :
    (operator μ K κ bound hupper hdom hκmass hK hn hmass hsym f : X → ℝ) =ᵐ[μ]
      action μ κ f :=
  linearMap_ae μ K κ bound hupper hdom hκmass hK hn hmass hsym f

theorem norm_operator_le : ‖operator μ K κ bound hupper hdom hκmass hK hn hmass hsym‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one
    (fun f ↦ by simpa only [one_mul] using
      norm_linearMap_le μ K κ bound hupper hdom hκmass hK hn hmass hsym f)

end BCCK.DominatedKernelL2
