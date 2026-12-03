module
public import BCCK.HeatKernelPointwise

/-! # Pointwise heat bounds from almost-everywhere bounds -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Topology

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHeatBoundsEverywhere

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

private theorem le_everywhere {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) [Measure.IsOpenPosMeasure ν] {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ᵐ z ∂ν, f z ≤ g z) (z : Y) :
    f z ≤ g z :=
  (isClosed_le hf hg).closure_subset ((ν.dense_of_ae hfg) z)

/-- At each positive time, the original continuous heat kernel satisfies
the almost-everywhere sub-Gaussian bounds at every pair of points. -/
theorem of_ahlfors (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ)
    (hcμ : 0 < cμ) (hdw : 2 ≤ dw)
    (hμLower : ∀ x : X, ∀ r > 0, ENNReal.ofReal (cμ * r ^ dh) ≤ μ (Metric.ball x r))
    (hμUpper : ∀ x : X, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (Cμ * r ^ dh))
    (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2) {z | 0 < z.1})
    (c C : ℝ) (t : ℝ) (ht : 0 < t)
    (h : ∀ᵐ z ∂μ.prod μ,
      c * t ^ (-dh / dw) *
        Real.exp (-(C * (dist z.1 z.2 ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t z.1 z.2 ∧
      p t z.1 z.2 ≤ C * t ^ (-dh / dw) *
        Real.exp (-(c * (dist z.1 z.2 ^ dw / t) ^ (1 / (dw - 1))))) :
    ∀ x y : X,
      c * t ^ (-dh / dw) *
        Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y ∧
      p t x y ≤ C * t ^ (-dh / dw) *
        Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ hμUpper
  let : Measure.IsOpenPosMeasure μ :=
    HeatKernelPointwise.openPos_of_lower μ dh cμ hcμ hμLower
  have hpair : Continuous (fun z : X × X ↦ p t z.1 z.2) := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht] using
      PositiveTimeHeat.continuous_slice p hp t ht
  have hd : Continuous (fun z : X × X ↦ (dist z.1 z.2 ^ dw / t) ^ (1 / (dw - 1))) :=
    (Real.continuous_rpow_const (div_nonneg zero_le_one (by linarith) : 0 ≤ 1 / (dw - 1))).comp
      (((Real.continuous_rpow_const (by linarith : 0 ≤ dw)).comp
        (continuous_fst.dist continuous_snd)).div_const t)
  have hbound (a b : ℝ) :
      Continuous (fun z : X × X ↦ a * t ^ (-dh / dw) *
        Real.exp (-(b * (dist z.1 z.2 ^ dw / t) ^ (1 / (dw - 1))))) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul hd).neg))
  intro x y
  exact ⟨le_everywhere (μ.prod μ) (hbound c C) hpair (h.mono fun _ hz ↦ hz.1) (x, y),
    le_everywhere (μ.prod μ) hpair (hbound C c) (h.mono fun _ hz ↦ hz.2) (x, y)⟩

end BCCK.SourceHeatBoundsEverywhere
