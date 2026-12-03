module

public import BCCK.ColoredHeatChainEnergy

/-! # Decay of the actual positive-order source heat factor -/

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace BCCK.ColoredHeatDamping

theorem lag_eq (γ r C ρ β : ℝ) (hρ : 0 < ρ) :
    ColoredHeatChainEnergy.lagConstant γ r C ρ β =
      (β ^ 2 * HeatExponentialEnergy.coefficient γ r C * Real.Gamma (2 * γ - r + 1)) *
        ρ ^ (-(2 * γ - r + 1)) := by
  rw [ColoredHeatChainEnergy.lagConstant, one_div, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]
  ring

theorem tendsto_lag (γ r C β : ℝ) (hD : 0 < 1 + 2 * γ - r) :
    Tendsto (fun ρ ↦ ColoredHeatChainEnergy.lagConstant γ r C ρ β) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < 2 * γ - r + 1 by linarith)).const_mul
    (β ^ 2 * HeatExponentialEnergy.coefficient γ r C * Real.Gamma (2 * γ - r + 1))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  exact (lag_eq γ r C ρ β hρ).symm

theorem exists_damping (γ r C β q : ℝ) (hD : 0 < 1 + 2 * γ - r) (hq : 0 < q) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ColoredHeatChainEnergy.lagConstant γ r C ρ β < q :=
  ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_lag γ r C β hD).eventually (eventually_lt_nhds hq))).exists

end BCCK.ColoredHeatDamping
