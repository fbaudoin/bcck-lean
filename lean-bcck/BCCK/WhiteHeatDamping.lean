module
public import BCCK.WhiteHeatChainEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Actual damping choices for the original white heat-chain energy

The coefficient is the genuine Gamma/Laplace factor of the original energy
induction. Its strict Dalang exponent makes it arbitrarily small, for every
original coupling beta, without a small-coupling assumption.
-/

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace BCCK.WhiteHeatDamping

/-- The actual original one-step factor vanishes as the damping tends to infinity. -/
theorem tendsto_lagConstant (r C : ℝ) (hr : r < 1) :
    Tendsto (fun ρ : ℝ ↦ WhiteHeatChainEnergy.lagConstant r C ρ) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < -r + 1 by linarith)).const_mul
    ((C * 2 ^ (-r)) * Real.Gamma (-r + 1))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  simp only [WhiteHeatChainEnergy.lagConstant, one_div, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]
  ring

/-- Every original coupling admits positive damping making the actual heat factor less than q. -/
theorem exists_damping (r C β q : ℝ) (hr : r < 1) (hq : 0 < q) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ < q := by
  have h := (tendsto_lagConstant r C hr).const_mul (β ^ 2)
  have he : ∀ᶠ ρ : ℝ in atTop, β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ < q :=
    h.eventually (by simpa only [mul_zero] using (eventually_lt_nhds hq))
  exact ((eventually_ge_atTop (1 : ℝ)).and he).exists

end BCCK.WhiteHeatDamping
