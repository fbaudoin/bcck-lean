module

public import BCCK.HeatSpatialSmoothing
public import BCCK.HeatWeightedTimeIncrement

/-! # Weighted original spatial heat increments under explicit source wBE -/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.HeatWeightedSpaceIncrement

def coefficient (r q c C A θ : ℝ) : ℝ :=
  A^θ * HeatKernelFractionalPower.coefficient r q c C θ

theorem coefficient_pos (r q c C A θ : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hA : 0 < A) (hθ : θ < 1) : 0 < coefficient r q c C A θ :=
  mul_pos (Real.rpow_pos_of_pos hA _)
    (HeatKernelFractionalPower.coefficient_pos r q c C θ hc hC hθ)

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw q c C : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hn : ∀ t > 0, ∀ x z, 0 ≤ p t x z)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))

include hq hc hC hn hlower hupper in
/-- Spatial smoothing interpolates with positivity, retaining both original dilated endpoints. -/
theorem bound_fixed (κ A : ℝ) (hA : 0 < A)
    (hspace : ∀ t > 0, ∀ x y z,
      |p t x z - p t y z| ≤ A * dist x y ^ κ * t ^ (-r - κ / dw))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (t : ℝ) (ht : 0 < t) (x y z : X) :
    |p t x z - p t y z| ≤ coefficient r q c C A θ * (dist x y / t ^ (1 / dw)) ^ (κ * θ) *
      (p (HeatKernelFractionalPower.dilation q c C θ * t) x z +
        p (HeatKernelFractionalPower.dilation q c C θ * t) y z) := by
  let B := HeatKernelFractionalPower.coefficient r q c C θ
  let d := HeatKernelFractionalPower.dilation q c C θ
  have hpower := HeatKernelFractionalPower.bound_fixed
    p r dw q c C hq hc hC hn hlower hupper θ hθ1
  have hsum : |p t x z - p t y z| ≤ p t x z + p t y z :=
    abs_sub_le_iff.mpr ⟨by linarith [hn t ht x z, hn t ht y z],
      by linarith [hn t ht x z, hn t ht y z]⟩
  have hi := HeatWeightedTimeIncrement.interpolate _ _ _ _ θ (abs_nonneg _)
    (hn t ht x z) (hn t ht y z) hθ hθ1 (hspace t ht x y z) hsum
  have hpowers : p t x z ^ (1 - θ) + p t y z ^ (1 - θ) ≤
      B * t ^ (θ * r) * (p (d * t) x z + p (d * t) y z) := by
    simpa only [mul_add] using add_le_add (hpower t ht x z) (hpower t ht y z)
  have hbase : 0 ≤ A * dist x y ^ κ * t ^ (-r - κ / dw) :=
    mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg dist_nonneg _)) (Real.rpow_nonneg ht.le _)
  calc
    _ ≤ (A * dist x y ^ κ * t ^ (-r - κ / dw)) ^ θ *
        (p t x z ^ (1 - θ) + p t y z ^ (1 - θ)) := hi
    _ ≤ (A * dist x y ^ κ * t ^ (-r - κ / dw)) ^ θ *
        (B * t ^ (θ * r) * (p (d * t) x z + p (d * t) y z)) :=
      mul_le_mul_of_nonneg_left hpowers (Real.rpow_nonneg hbase _)
    _ = _ := by
      change _ = (A^θ * B) * _ * _
      rw [Real.mul_rpow (mul_nonneg hA.le (Real.rpow_nonneg dist_nonneg _))
        (Real.rpow_nonneg ht.le _), Real.mul_rpow hA.le (Real.rpow_nonneg dist_nonneg _),
        ← Real.rpow_mul dist_nonneg, ← Real.rpow_mul ht.le,
        Real.div_rpow dist_nonneg (Real.rpow_nonneg ht.le _),
        ← Real.rpow_mul ht.le]
      simp only [div_eq_mul_inv]
      rw [← Real.rpow_neg ht.le]
      have he : t ^ ((-r - κ / dw) * θ) * t ^ (θ * r) = t ^ (-(1 / dw * (κ * θ))) := by
        rw [← Real.rpow_add ht]
        congr 1
        ring
      calc
        _ = (A ^ θ * B * dist x y ^ (κ * θ) *
          (p (d * t) x z + p (d * t) y z)) *
            (t ^ ((-r - κ / dw) * θ) * t ^ (θ * r)) := by
              simp only [div_eq_mul_inv]
              ring
        _ = _ := by
          rw [he]
          simp only [div_eq_mul_inv]
          ring

include hq hc hC hn hlower hupper in
/-- The original existence form of the weighted spatial estimate. -/
theorem bound (κ A : ℝ) (hA : 0 < A)
    (hspace : ∀ t > 0, ∀ x y z,
      |p t x z - p t y z| ≤ A * dist x y ^ κ * t ^ (-r - κ / dw))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℝ, 1 ≤ d ∧ ∀ t > 0, ∀ x y z,
      |p t x z - p t y z| ≤ K * (dist x y / t ^ (1 / dw)) ^ (κ * θ) *
        (p (d * t) x z + p (d * t) y z) :=
  ⟨coefficient r q c C A θ, coefficient_pos r q c C A θ hc hC hA hθ1,
    HeatKernelFractionalPower.dilation q c C θ,
    HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1,
    bound_fixed p r dw q c C hq hc hC hn hlower hupper κ A hA hspace θ hθ hθ1⟩

end BCCK.HeatWeightedSpaceIncrement

namespace BCCK.SourceHeatWeightedSpaceIncrement

def coefficient (r dw q c C κ W θ : ℝ) : ℝ :=
  HeatWeightedSpaceIncrement.coefficient r q c C
    (HeatSpatialSmoothing.coefficient κ dw r W C) θ

theorem coefficient_pos (r dw q c C κ W θ : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hW : 0 < W) (hθ : θ < 1) : 0 < coefficient r dw q c C κ W θ :=
  HeatWeightedSpaceIncrement.coefficient_pos r q c C _ θ hc hC
    (HeatSpatialSmoothing.coefficient_pos κ dw r W C hW hC) hθ

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r dw q c C : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))

include k hq hc hC hlower hupper in
/-- The specified original bounded-observable wBE assumption derives weighted spatial increments. -/
theorem bound_fixed (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (t : ℝ) (ht : 0 < t) (x y z : X) :
    |p t x z - p t y z| ≤ coefficient r dw q c C κ W θ *
      (dist x y / t ^ (1 / dw)) ^ (κ * θ) *
      (p (HeatKernelFractionalPower.dilation q c C θ * t) x z +
        p (HeatKernelFractionalPower.dilation q c C θ * t) y z) := by
  have hu : ∀ t > 0, ∀ x z, p t x z ≤ C * t ^ (-r) := by
    intro t ht x z
    apply (hupper t ht x z).trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hc.le (Real.rpow_nonneg
          (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _))))
      (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))
  exact HeatWeightedSpaceIncrement.bound_fixed p r dw q c C hq hc hC k.nonneg hlower hupper κ
    (HeatSpatialSmoothing.coefficient κ dw r W C)
    (HeatSpatialSmoothing.coefficient_pos κ dw r W C hW hC)
    (HeatSpatialSmoothing.kernel_bound μ p k.nonneg k.measurable k.chapman r C hC.le hu
      κ dw W hW.le hw) θ hθ hθ1 t ht x y z

include k hq hc hC hlower hupper in
/-- The original existence form of the source weighted spatial estimate. -/
theorem bound (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℝ, 1 ≤ d ∧ ∀ t > 0, ∀ x y z,
      |p t x z - p t y z| ≤ K * (dist x y / t ^ (1 / dw)) ^ (κ * θ) *
        (p (d * t) x z + p (d * t) y z) :=
  ⟨coefficient r dw q c C κ W θ, coefficient_pos r dw q c C κ W θ hc hC hW hθ1,
    HeatKernelFractionalPower.dilation q c C θ,
    HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1,
    bound_fixed μ p k r dw q c C hq hc hC hlower hupper κ W hW hw θ hθ hθ1⟩

end BCCK.SourceHeatWeightedSpaceIncrement
