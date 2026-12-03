module

public import BCCK.SemigroupTimeAverage
public import BCCK.SemigroupGeneratorDerivative
public import Mathlib.MeasureTheory.Function.LpOrder

/-! # Nonnegative generator-core approximants in the original spatial L² -/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.PositiveSemigroupCore

local instance l2OrderedModule {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) :
    IsOrderedModule ℝ (Lp ℝ 2 ν) where
  smul_le_smul_of_nonneg_left a ha f g h := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [(Lp.coeFn_le f g).mpr h,Lp.coeFn_smul a f,Lp.coeFn_smul a g] with x hx hf hg
    rw [hf,hg,Pi.smul_apply,Pi.smul_apply]
    exact smul_le_smul_of_nonneg_left hx ha
  smul_le_smul_of_nonneg_right f hf a b h := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf,Lp.coeFn_smul a f,Lp.coeFn_smul b f] with x hx ha hb
    rw [ha,hb,Pi.smul_apply,Pi.smul_apply]
    exact smul_le_smul_of_nonneg_right h hx

variable {S X : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [MeasurableSpace X] {μ : Measure X}
  (T : ℝ≥0 → S →L[ℝ] S) (J : S →L[ℝ] Lp ℝ 2 μ)
  (hc : ∀ f : S, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ S)
  (hpos : ∀ t f, 0 ≤ J f → 0 ≤ J (T t f))

local notation "P" => SourceSemigroupKernelSymmetry.extend T

include hc hpos in
/-- Averaging the actual positive orbit retains positivity of the original
spatial L² vector, including at arbitrarily small positive interval lengths. -/
theorem average_nonneg (f : S) (hf : 0 ≤ J f) (t : ℝ) (ht : 0 < t) :
    0 ≤ J (SemigroupTimeAverage.average T t f) := by
  have hi : IntervalIntegrable (fun q : ℝ ↦ P q f) volume 0 t :=
    (SourceSemigroupKernelSymmetry.continuous_extend T hc f).intervalIntegrable 0 t
  rw [SemigroupTimeAverage.average,map_smul,SemigroupTimeAverage.value,
    ← J.intervalIntegral_comp_comm hi, intervalIntegral.integral_of_le ht.le]
  apply smul_nonneg (inv_nonneg.mpr ht.le)
  exact integral_nonneg (fun s ↦ hpos s.toNNReal f hf)

include hc hadd in
/-- A genuine generator-domain vector is differentiable at positive times,
and its positive-time value and derivative belong to the same generator graph. -/
theorem derivative_and_graph (f a : S) (hf : SemigroupGeneratorGraph.HasRightDerivative T f a)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun q : ℝ ↦ P q f) (P t a) t ∧
    SemigroupGeneratorGraph.HasRightDerivative T (P t f) (P t a) := by
  have he (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) : (P q).comp (P r) = P (q+r) := by
    simpa only [SourceSemigroupKernelSymmetry.extend,Real.toNNReal_add hq hr] using hadd q.toNNReal r.toNNReal
  have hd := SemigroupGeneratorDerivative.hasDerivAt_time P he
    (SourceSemigroupKernelSymmetry.continuous_extend T hc) hf t ht
  refine ⟨hd,?_⟩
  have hs := hd.scomp_of_eq 0 ((hasDerivAt_id (0:ℝ)).add_const t) (by simp)
  simp only [one_smul] at hs
  apply hs.hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
  intro q hq
  exact congrArg (fun F : S →L[ℝ] S ↦ F f) (he q t hq ht.le)

include hcon hc hadd hzero hpos in
/-- A norm-convergent, nonnegative family in the literal original generator domain. -/
theorem exists_nonneg_core (f : S) (hf : 0 ≤ J f) :
    ∃ g : ℝ → S, Tendsto g (𝓝[>] (0:ℝ)) (𝓝 f) ∧ ∀ t > 0,
      0 ≤ J (g t) ∧ ∃ a, SemigroupGeneratorGraph.HasRightDerivative T (g t) a := by
  refine ⟨fun t ↦ SemigroupTimeAverage.average T t f,
    SemigroupTimeAverage.tendsto_average T hc hzero f,?_⟩
  intro t ht
  exact ⟨average_nonneg T J hc hpos f hf t ht,_,SemigroupTimeAverage.hasRightDerivative_average
    T hc hcon hadd hzero t ht.le f⟩

end BCCK.PositiveSemigroupCore
