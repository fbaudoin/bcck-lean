module

public import BCCK.RieszKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Off-diagonal blowup from the genuine negative distance power

The positive lower Riesz bound forces divergence as the other endpoint approaches
a fixed point through distinct points. The extended-real limit retains infinity;
no point evaluation vector is needed.
-/

@[expose] public section

open Filter Metric
open scoped Topology ENNReal

namespace BCCK.RieszBlowup

variable {X : Type*} [MetricSpace X]

/-- A negative power of endpoint distance diverges along the punctured neighborhood. -/
theorem of_power_lower_bound (K : X → X → ℝ≥0∞) (x : X) (a c : ℝ)
    (ha : a < 0) (hc : 0 < c)
    (hlower : ∀ y : X, x ≠ y → ENNReal.ofReal (c * dist x y ^ a) ≤ K x y) :
    Tendsto (K x) (𝓝[≠] x) (𝓝 ∞) := by
  have hd : Tendsto (fun y : X ↦ dist x y) (𝓝[≠] x) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hdx : ContinuousAt (fun y : X ↦ dist x y) x :=
        continuousAt_const.dist continuousAt_id
      simpa using hdx.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact dist_pos.mpr (by simpa [ne_comm] using hy)
  have hpow := (tendsto_rpow_neg_nhdsGT_zero ha).comp hd
  have hmul := hpow.const_mul_atTop hc
  have ht := ENNReal.tendsto_ofReal_atTop.comp hmul
  apply tendsto_nhds_top_mono ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hlower y (by simpa [ne_comm] using hy)

end BCCK.RieszBlowup
