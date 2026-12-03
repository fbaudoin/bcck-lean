module
public import BCCK.AssociatedFormAction
public import BCCK.SemigroupGeneratorDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The actual orbit integral in the original form space -/

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section

namespace BCCK.AssociatedFormDynkin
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
local notation "P" => SourceSemigroupKernelSymmetry.extend T

theorem form_orbit_continuous (v : V) : Continuous (fun s : ℝ ↦ B s.toNNReal v) :=
  (AssociatedFormAction.continuous_orbit j hj T hc hcon hsym hadd hzero hassoc v).comp
    continuous_real_toNNReal

/-- If the ambient generator's value is itself a form vector, the orbit integral
holds in the actual form norm. -/
theorem orbit_integral (u v : V) (h : ClosedFormAssociation.WeakGraph j (j u) (j v))
    (t : ℝ≥0) :
    (∫ s in (0:ℝ)..(t:ℝ), B s.toNNReal v) = B t u-u := by
  apply hj
  rw [← j.intervalIntegral_comp_comm ((form_orbit_continuous j hj T hc hcon hsym hadd hzero hassoc v).intervalIntegrable _ _)]
  simp only [ambient_action,map_sub]
  have hco := SemigroupGeneratorDerivative.integral_orbit P
    (SourceSemigroupKernelSymmetry.extend_comp T hadd)
    (SourceSemigroupKernelSymmetry.continuous_extend T hc) ((hassoc _ _).mpr h)
    (t:ℝ) t.property
  simpa only [SourceSemigroupKernelSymmetry.extend,Real.toNNReal_coe,
    Real.toNNReal_zero,hzero,ContinuousLinearMap.id_apply] using hco

end BCCK.AssociatedFormDynkin
