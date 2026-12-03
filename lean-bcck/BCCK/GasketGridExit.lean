module
public import BCCK.GasketExitTest
public import BCCK.GasketTransition
public import BCCK.DiscreteGridObservableExit

/-! # The literal canonical gasket grid has a uniform exit estimate -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketGridExit
open GasketDilationSpace GasketNormalizedMeasure GasketHeatEvaluation
open GasketHeatPointEvaluation GasketTransition GasketEnergyHilbert

local notation "μ" => normalized
local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "j" => GasketEnergyHilbert.inclusion
local notation "R" => GasketUniformCutoff.radius

theorem integral_transition_form (h : ℝ≥0) (hh : 0 < h) (x : Space) (v : Domain) :
    (∫ y, evaluation y v ∂transition h x) = evaluation x (formAction S h v) := by
  have hd := density_row (h:ℝ) x
  rw [transition_pos h hh x,integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) (fun y ↦ evaluation y v), ← integral_eq_form_action S h hh x v]
  apply integral_congr_ae
  filter_upwards [evaluation_ae v] with y hy
  change (ENNReal.ofReal (GasketCanonicalHeat.kernel h x y)).toReal * evaluation y v =
    GasketCanonicalHeat.kernel h x y * (j v) y
  rw [ENNReal.toReal_ofReal (GasketCanonicalHeat.nonnegative_kernel (h:ℝ) hh x y),hy]

/-- Exit from the actual intrinsic ball, observed at all grid times up to the given step. -/
theorem exit_probability_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Space) (h : ℝ≥0), 0 < h → ∀ N : ℕ,
      (DiscreteMarkovGrid.law (transition h) x).real
        (DiscreteGridFirstExit.exitEvent (GasketBallVolume.ball x R)ᶜ N) ≤
          (1/8+(N:ℝ)*C*(h:ℝ))/(7/8) := by
  obtain ⟨C,hC,H⟩ := GasketExitTest.exists_exit_test
  refine ⟨C,hC,fun x h hh N ↦ ?_⟩
  obtain ⟨v,hv,hx,hout,hbd⟩ := H x
  have hc : Continuous (fun y : Space ↦ evaluation y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp continuous_evaluation
  have hball := ball_measurable x R
  refine DiscreteGridObservableExit.exit_probability_le (transition h) x _ hball.compl
    (fun y ↦ evaluation y v) hc.measurable (fun y ↦ (hv y).1) (fun y ↦ (hv y).2)
    hx hout C h hC.le h.property (fun z ↦ ?_) N
  rw [integral_transition_form h hh z v,← Real.norm_eq_abs]
  exact hbd h z

end BCCK.GasketGridExit
