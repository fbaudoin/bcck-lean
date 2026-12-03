module
public import BCCK.DominatedKernelL2
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual strong L² limits of kernels dominated by the original heat rows

A pointwise scalar row-integral limit is upgraded by a genuine integrable
squared majorant derived from the common symmetric Markov heat rows.
No spatial finite-volume or supplied operator-convergence premise is used.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace BCCK.DominatedKernelStrongLimit
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (K : X → X → ℝ) (hK : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
  (hmass : ∀ x, (∫ y, K x y ∂μ) = 1) (hsym : ∀ x y, K x y = K y x)
  (bound : ℝ) (hupper : ∀ x y, K x y ≤ bound)
  (κ : Kernel X X) [IsFiniteKernel κ] (κn : ℕ → Kernel X X)
  [∀ n, IsFiniteKernel (κn n)]
  (hdom : ∀ x, κ x ≤ HeatL2Operator.rowMeasure μ K x)
  (hdomn : ∀ n x, κn n x ≤ HeatL2Operator.rowMeasure μ K x)
  (hm : ∀ x, κ x univ ≤ 1) (hmn : ∀ n x, κn n x univ ≤ 1)
local notation "A" => DominatedKernelL2.operator μ K κ bound hupper hdom hm hK hn hmass hsym
local notation "An" => fun n ↦ DominatedKernelL2.operator μ K (κn n) bound hupper
  (hdomn n) (hmn n) hK hn hmass hsym
local notation "a" => DominatedKernelL2.action μ κ
local notation "an" => fun n ↦ DominatedKernelL2.action μ (κn n)

include hupper hdom hdomn hm hmn hK hn hmass hsym in
/-- Actual scalar row limits imply strong convergence of the derived original L² operators. -/
theorem tendsto (f : Lp ℝ 2 μ)
    (hl : ∀ x, Tendsto (fun n ↦ an n f x) atTop (𝓝 (a f x))) :
    Tendsto (fun n ↦ An n f) atTop (𝓝 (A f)) := by
  let G := fun x ↦ ∫ y, K x y * f y ^ 2 ∂μ
  have hG : Integrable G μ :=
    (HeatL2Operator.integrable_square_kernel μ K hK hn hmass hsym f).integral_prod_left
  have hbound (n : ℕ) (x : X) : (an n f x - a f x)^2 ≤ 4*G x := by
    have ha := DominatedKernelL2.action_sq_le_heat μ K (κn n) bound hupper
      (hdomn n) (hmn n) hK hn f x
    have hb := DominatedKernelL2.action_sq_le_heat μ K κ bound hupper hdom hm hK hn f x
    nlinarith [sq_nonneg (an n f x + a f x)]
  have hi : Tendsto (fun n ↦ ∫ x, (an n f x - a f x)^2 ∂μ) atTop (𝓝 (0 : ℝ)) := by
    have hzero : (∫ x, (0 : ℝ) ∂μ) = 0 := by simp
    rw [← hzero]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ 4*G x)
    · intro n
      exact ((DominatedKernelL2.measurable_action μ (κn n) f).sub
        (DominatedKernelL2.measurable_action μ κ f)).pow_const 2 |>.aestronglyMeasurable
    · exact hG.const_mul 4
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound n x
    · apply Eventually.of_forall
      intro x
      simpa only [sub_self,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
        ((hl x).sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ a f x) atTop (𝓝 (a f x)))).pow 2
  have he (n : ℕ) : ‖An n f - A f‖^2 = ∫ x, (an n f x - a f x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (An n f) (A f),
      DominatedKernelL2.operator_ae μ K (κn n) bound hupper (hdomn n) (hmn n)
        hK hn hmass hsym f,
      DominatedKernelL2.operator_ae μ K κ bound hupper hdom hm hK hn hmass hsym f] with x hx hy hz
    rw [hx,Pi.sub_apply,hy,hz,pow_two]
  have hsq : Tendsto (fun n ↦ ‖An n f-A f‖^2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [he] using hi
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using hnorm
end BCCK.DominatedKernelStrongLimit
