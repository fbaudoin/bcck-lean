module
public import BCCK.AssociatedResolventVariation
public import BCCK.GasketHeatDynkin

/-! # Uniform approximation of finite-energy profiles by resolvent profiles -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketResolventUniform
open GasketDilationSpace GasketNormalizedMeasure GasketHeatEvaluation
open GasketEnergyHilbert GasketDimensions GasketLocalResistance

local notation "μ" => normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "E" => ClosedFormAssociation.energy j
local notation "Q" => ClosedFormYosidaResolvent.small j

/-- Selecting the averaging radius gives an exact quantitative point evaluation bound. -/
theorem eval_bound (r : ℝ) (hr : 0 < r) (x : Space) (u : Domain) :
    |evaluation x u| ≤ ‖j u‖ / Real.sqrt ((μ).real (GasketBallVolume.ball x r)) +
      coefficient r * Real.sqrt (E u u) := by
  change |linearEval x u| ≤ _
  exact ClosedFormEvaluation.bound_on_set μ j linearEval linearEval_ae x u _
    (ball_measurable x r) (ball_pos x r hr) (ball_finite x r hr) _
    (fun y hy ↦ oscillation_energy r hr x y hy u)

private theorem choose_radius (M ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, coefficient r * Real.sqrt (4*M) < ε/2 := by
  have hc : Continuous (fun r : ℝ ↦ coefficient r * Real.sqrt (4*M)) := by
    unfold coefficient
    exact (continuous_const.mul (continuous_id.rpow_const
      (fun _ ↦ Or.inr (half_pos resistanceExponent_pos).le))).mul continuous_const
  have hz : coefficient 0 * Real.sqrt (4*M) = 0 := by
    rw [coefficient,Real.zero_rpow (half_pos resistanceExponent_pos).ne',mul_zero,zero_mul]
  obtain ⟨r,hr,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0))
    (ε/2) (half_pos hε)
  have hsmall := hd (show dist (r/2) 0 < r by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (half_pos hr).le]
    linarith)
  rw [hz,Real.dist_eq,sub_zero] at hsmall
  exact ⟨r/2,half_pos hr,(le_abs_self _).trans_lt hsmall⟩

/-- One small positive shift works uniformly for every profile in the specified energy sublevel. -/
theorem uniform_profile_approximation (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u : Domain, E u u ≤ M →
      ∃ v : Domain, j v = Q δ (j u) ∧ ∀ x : Space, |evaluation x v-evaluation x u| < ε := by
  obtain ⟨c,C,hc,_,hA⟩ := GasketBallVolume.ahlfors
  obtain ⟨r,hr,hrc⟩ := choose_radius M ε hε
  let d := Real.sqrt (c*r^hausdorff)
  have hd : 0 < d := Real.sqrt_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hr _))
  let δ := min 1 ((ε*d/2)^2/(M+1))
  have hδ : 0 < δ := lt_min one_pos (div_pos (by positivity) (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  refine ⟨δ,hδ,hδ₁,fun u hu ↦ ?_⟩
  obtain ⟨v,hv,_,hL,hE⟩ :=
    AssociatedResolventVariation.resolvent_error j GasketEnergyHilbert.ambient_norm_le δ hδ hδ₁ u
  refine ⟨v,hv,fun x ↦ ?_⟩
  have hroot : d ≤ Real.sqrt ((μ).real (GasketBallVolume.ball x r)) := by
    apply Real.sqrt_le_sqrt
    have h := ENNReal.toReal_mono (ball_finite x r hr) (hA x r hr).1
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hr.le _))] at h
  have hL' : ‖j (v-u)‖ ≤ ε*d/2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [map_sub]
    apply hL.trans
    have hf := (le_div_iff₀ (by positivity : 0 < M+1)).mp
      (min_le_right 1 ((ε*d/2)^2/(M+1)))
    have hn := mul_le_mul_of_nonneg_left hu hδ.le
    linarith [mul_nonneg hδ.le hM]
  have hE' : Real.sqrt (E (v-u) (v-u)) ≤ Real.sqrt (4*M) :=
    Real.sqrt_le_sqrt (hE.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
  rw [← map_sub]
  refine (eval_bound r hr x (v-u)).trans_lt ?_
  have hl : ‖j (v-u)‖ / Real.sqrt ((μ).real (GasketBallVolume.ball x r)) ≤ ε/2 := by
    apply (div_le_iff₀ (hd.trans_le hroot)).mpr
    exact hL'.trans (by
      rw [show ε*d/2 = (ε/2)*d by ring]
      exact mul_le_mul_of_nonneg_left hroot (half_pos hε).le)
  have hh := (mul_le_mul_of_nonneg_left hE' (coefficient_nonneg r hr.le)).trans_lt hrc
  linarith

end BCCK.GasketResolventUniform
