module
public import BCCK.L2ZeroExtension
public import PAM.L2Pairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!
# Continuous actual L² sections from a bounded finite-measure family

Actual toLp distances are squared-integral distances. Finite-measure dominated
convergence gives L² continuity. Isometric zero extension transfers these same
classes and representatives to the original measure.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.BoundedL2Sections
variable {A Y : Type*} [MetricSpace A] [MeasurableSpace Y]
  (ν : Measure Y) [IsFiniteMeasure ν] (f : A → Y → ℝ)
  (hm : ∀ x, AEStronglyMeasurable (f x) ν) (M : ℝ) (hM : 0 ≤ M)
  (hb : ∀ x y, ‖f x y‖ ≤ M)
def value (x : A) : Lp ℝ 2 ν := (MemLp.of_bound (hm x) M (Eventually.of_forall (hb x))).toLp (f x)
omit [MetricSpace A] in
theorem value_ae (x : A) : (value ν f hm M hb x : Y → ℝ) =ᵐ[ν] f x :=
  (MemLp.of_bound (hm x) M (Eventually.of_forall (hb x))).coeFn_toLp
local notation "V" => value ν f hm M hb
omit [MetricSpace A] hM in
theorem dist_sq (x x₀ : A) : dist (V x) (V x₀)^2 = ∫ y, ‖f x y-f x₀ y‖^2 ∂ν := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [value_ae ν f hm M hb x,value_ae ν f hm M hb x₀,Lp.coeFn_sub (V x) (V x₀)] with y hy hy0 hsub
  rw [hsub]
  dsimp only [Pi.sub_apply]
  rw [hy,hy0,Real.norm_eq_abs,sq_abs,pow_two]
include hM in
theorem continuousOn_value (U : Set A) (hc : ∀ y, ContinuousOn (fun x ↦ f x y) U) :
    ContinuousOn V U := by
  intro x₀ hx₀
  have hsq : ContinuousOn (fun x ↦ ∫ y, ‖f x y-f x₀ y‖^2 ∂ν) U := by
    apply continuousOn_of_dominated (bound := fun _ ↦ (2*M)^2)
    · intro x _
      simpa only [Pi.sub_apply,Pi.pow_apply] using ((hm x).sub (hm x₀)).norm.fun_pow 2
    · intro x _
      apply Eventually.of_forall
      intro y
      have hle : ‖f x y-f x₀ y‖ ≤ 2*M := (norm_sub_le _ _).trans (by linarith [hb x y,hb x₀ y])
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (f x y-f x₀ y)]
    · exact integrable_const _
    · exact Eventually.of_forall (fun y ↦ ((hc y).sub continuousOn_const).norm.pow 2)
  have he : (fun x ↦ ∫ y, ‖f x y-f x₀ y‖^2 ∂ν) = fun x ↦ dist (V x) (V x₀)^2 :=
    funext (fun x ↦ (dist_sq ν f hm M hb x x₀).symm)
  rw [he] at hsq
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt (hsq x₀ hx₀)).tendsto
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg dist_nonneg,dist_self,abs_zero] using h
end BCCK.BoundedL2Sections
namespace BCCK.BoundedL2SectionsExtension
variable {A Y : Type*} [MetricSpace A] [MeasurableSpace Y]
  (μ : Measure Y) (U : Set Y) (hU : MeasurableSet U) (hfin : μ U < ∞)
  (f : A → Y → ℝ) (hm : ∀ x, AEStronglyMeasurable (f x) μ)
  (M : ℝ) (hb : ∀ x y, ‖f x y‖ ≤ M)
def value (x : A) : Lp ℝ 2 μ := by
  let : IsFiniteMeasure (μ.restrict U) := ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  exact L2ZeroExtension.extension U hU
    (BoundedL2Sections.value (μ.restrict U) f (fun x ↦ (hm x).restrict) M hb x)
local notation "V" => value μ U hU hfin f hm M hb
omit [MetricSpace A] in
theorem value_ae (x : A) : (V x : Y → ℝ) =ᵐ[μ] U.indicator (f x) := by
  let : IsFiniteMeasure (μ.restrict U) := ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  exact L2ZeroExtension.extension_toLp_ae U hU (f x)
    (MemLp.of_bound (hm x).restrict M (Eventually.of_forall (hb x)))
theorem continuousOn_value (hM : 0 ≤ M) (S : Set A)
    (hc : ∀ y, ContinuousOn (fun x ↦ f x y) S) : ContinuousOn V S := by
  let : IsFiniteMeasure (μ.restrict U) := ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  exact (L2ZeroExtension.extension U hU).continuous.comp_continuousOn
    (BoundedL2Sections.continuousOn_value (μ.restrict U) f
      (fun x ↦ (hm x).restrict) M hM hb S hc)
end BCCK.BoundedL2SectionsExtension
