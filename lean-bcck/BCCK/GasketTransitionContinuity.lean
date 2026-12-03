module
public import BCCK.GasketTransition
public import BCCK.HeatStrongFeller
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Joint continuity of the actual positive-time transition laws -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketTransitionContinuity
open GasketDilationSpace GasketNormalizedMeasure GasketTransition GasketCanonicalHeat

local notation "I" => Ioi (0 : ℝ≥0)
local notation "μ" => normalized

theorem integral_row (t : ℝ≥0) (ht : 0 < t) (x : Space) (f : Space → ℝ) :
    (∫ y, f y ∂transition t x) = ∫ y, kernel t x y * f y ∂μ := by
  rw [transition_pos t ht x,integral_withDensity_eq_integral_toReal_smul
    (density_row t x) (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (ENNReal.ofReal (kernel t x y)).toReal * f y = _
  rw [ENNReal.toReal_ofReal (nonnegative_kernel t ht x y)]

theorem continuous_average (f : Space → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ y, ‖f y‖ ≤ C) :
    Continuous (fun a : I × Space ↦ ∫ y, f y ∂transition a.1 a.2) := by
  let K (a : I × Space) := kernel a.1 a.2
  have hc (y : Space) : Continuous (fun a ↦ K a y) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have ho : IsOpen {q : ℝ × (Space × Space) | 0 < q.1} :=
      isOpen_lt continuous_const continuous_fst
    have hm : Continuous (fun z : I × Space ↦ (((z.1 : ℝ≥0) : ℝ),(z.2,y))) := by
      fun_prop
    exact (continuousOn_kernel.continuousAt (ho.mem_nhds a.1.property)).comp hm.continuousAt
  have hEq : (fun a : I × Space ↦ ∫ y, f y ∂transition a.1 a.2) =
      (fun a ↦ ∫ y, K a y * f y ∂μ) :=
    funext fun a ↦ integral_row a.1 a.1.property a.2 f
  rw [hEq]
  apply continuous_iff_continuousAt.mpr
  intro a
  exact HeatStrongFeller.continuousAt_bounded_integral μ K
    (fun b ↦ integrable_row b.1 b.1.property b.2)
    (fun b z ↦ nonnegative_kernel b.1 b.1.property b.2 z)
    (fun b ↦ integral_one b.1 b.1.property b.2) a
    (fun z ↦ (hc z).continuousAt) f hf C hC

theorem continuous_probabilities :
    Continuous (fun a : I × Space ↦ (transition a.1 a.2).toProbabilityMeasure) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  exact continuous_average f f.continuous.measurable ‖f‖ f.norm_coe_le_norm

theorem continuousOn_at_start (x : Space) :
    ContinuousOn (fun t ↦ (transition t x).toProbabilityMeasure) I := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_probabilities.comp (continuous_id.prodMk continuous_const)

end BCCK.GasketTransitionContinuity
