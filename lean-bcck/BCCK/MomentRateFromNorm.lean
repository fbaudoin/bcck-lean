module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-! # Exponential finite-time norm lower bounds imply lower bounds on the moment rate -/

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace BCCK.MomentRateFromNorm

/-- A positive fixed prefactor disappears in the limiting logarithmic moment rate. -/
theorem lower (m : ℝ → ℝ) (q ℓ δ a : ℝ) (hq : 0 < q) (hδ : 0 < δ)
    (hm : ∀ᶠ t in atTop, 0 ≤ m t)
    (h : ∀ᶠ t in atTop, δ*Real.exp (t*a) ≤ (m t)^(1/q))
    (hRate : Tendsto (fun t ↦ Real.log (m t)/t) atTop (𝓝 ℓ)) : q*a ≤ ℓ := by
  have he : Tendsto (fun t : ℝ ↦ (q*Real.log δ)/t+q*a) atTop (𝓝 (q*a)) := by
    have hZero : Tendsto (fun t : ℝ ↦ (q*Real.log δ)/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_add] using hZero.add_const (q*a)
  apply le_of_tendsto_of_tendsto he hRate
  filter_upwards [h,hm,eventually_gt_atTop (0:ℝ)] with t ht hmt ht0
  have hpos : 0 < m t := by
    apply lt_of_le_of_ne hmt
    intro hz
    have hu := ht
    rw [← hz,Real.zero_rpow (one_div_pos.mpr hq).ne'] at hu
    exact (mul_pos hδ (Real.exp_pos _)).not_ge hu
  have hl := Real.log_le_log (mul_pos hδ (Real.exp_pos _)) ht
  rw [Real.log_mul hδ.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_rpow hpos] at hl
  have hmul := mul_le_mul_of_nonneg_left hl hq.le
  have hInv : q*(1/q)=1 := by field_simp
  rw [mul_add,← mul_assoc q (1/q),hInv,one_mul] at hmul
  have ht' := div_le_div_of_nonneg_right hmul ht0.le
  rw [add_div,show q*(t*a)/t=q*a by field_simp] at ht'
  exact ht'
end BCCK.MomentRateFromNorm
