module

public import Mathlib.MeasureTheory.Function.L2Space
public import PAM.L2Pairing
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Actual measurable-set multiplication as an orthogonal L² projection

The original L² class is multiplied by the literal measurable-set indicator.
The real linear contraction, representative formula, idempotence and symmetric
pairing are proved on the unchanged original measure, without finite total mass.
For a killed semigroup the set is the ball: this projection is its ambient
zero-time operator; no zero-time density domination is used.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace BCCK.L2SetProjection
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (hS : MeasurableSet S)

def linearMap : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator (f : X → ℝ))
  map_add' f g := by
    rw [← MemLp.toLp_add ((Lp.memLp f).indicator hS.nullMeasurableSet)
      ((Lp.memLp g).indicator hS.nullMeasurableSet)]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_add f g] with x hx
    by_cases hxS : x ∈ S <;>
      simp only [Set.indicator_apply, hxS, ite_true, ite_false, hx, Pi.add_apply, zero_add]
  map_smul' a f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul a ((Lp.memLp f).indicator hS.nullMeasurableSet)]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_smul a f] with x hx
    by_cases hxS : x ∈ S <;>
      simp only [Set.indicator_apply, hxS, ite_true, ite_false, hx, Pi.smul_apply, smul_zero]

theorem linearMap_ae (f : Lp ℝ 2 μ) :
    (linearMap μ S hS f : X → ℝ) =ᵐ[μ] S.indicator (f : X → ℝ) :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp

theorem norm_linearMap_le (f : Lp ℝ 2 μ) : ‖linearMap μ S hS f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator (f : X → ℝ))‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_indicator_le (f : X → ℝ) hS.nullMeasurableSet)

def operator : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (linearMap μ S hS).mkContinuous 1 (fun f ↦ by
    simpa only [one_mul] using norm_linearMap_le μ S hS f)

theorem operator_ae (f : Lp ℝ 2 μ) :
    (operator μ S hS f : X → ℝ) =ᵐ[μ] S.indicator (f : X → ℝ) := linearMap_ae μ S hS f

theorem norm_operator_le : ‖operator μ S hS‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (fun f ↦ by
    simpa only [one_mul] using norm_linearMap_le μ S hS f)

theorem idempotent : (operator μ S hS).comp (operator μ S hS) = operator μ S hS := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [operator_ae μ S hS (operator μ S hS f), operator_ae μ S hS f] with x hx hy
  change (operator μ S hS (operator μ S hS f) : X → ℝ) x = (operator μ S hS f : X → ℝ) x
  rw [hx, hy]
  by_cases hxS : x ∈ S <;>
    simp only [Set.indicator_apply, hxS, ite_true, ite_false, hy]

theorem inner_comm (f g : Lp ℝ 2 μ) :
    inner ℝ (operator μ S hS f) g = inner ℝ f (operator μ S hS g) := by
  rw [PAM.L2Pairing.inner_eq_integral_mul, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [operator_ae μ S hS f, operator_ae μ S hS g] with x hx hy
  rw [hx, hy]
  by_cases hxS : x ∈ S <;>
    simp only [Set.indicator_apply, hxS, ite_true, ite_false, zero_mul, mul_zero]

end BCCK.L2SetProjection
