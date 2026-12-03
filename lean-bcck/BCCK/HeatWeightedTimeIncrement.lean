module

public import BCCK.HeatKernelTimeIncrement
public import BCCK.HeatKernelFractionalPower

/-! # Weighted time increments with both original dilated heat kernels -/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.HeatWeightedTimeIncrement

def coefficient (r q c C A θ : ℝ) : ℝ :=
  A^θ * HeatKernelFractionalPower.coefficient r q c C θ * (2:ℝ)^(θ*r)

theorem coefficient_pos (r q c C A θ : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hA : 0 < A) (hθ : θ < 1) :
    0 < coefficient r q c C A θ :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos hA _)
    (HeatKernelFractionalPower.coefficient_pos r q c C θ hc hC hθ))
    (Real.rpow_pos_of_pos two_pos _)

/-- Elementary interpolation preserves the two distinct nonnegative summands. -/
theorem interpolate (u v a b θ : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : 0 < θ) (hθ1 : θ < 1) (huv : u ≤ v) (huab : u ≤ a + b) :
    u ≤ v ^ θ * (a ^ (1 - θ) + b ^ (1 - θ)) := by
  have hpow : u = u ^ θ * u ^ (1 - θ) := by
    rw [← Real.rpow_add_of_nonneg hu hθ.le (sub_pos.mpr hθ1).le]
    simp
  calc
    u = u ^ θ * u ^ (1 - θ) := hpow
    _ ≤ v ^ θ * (a + b) ^ (1 - θ) := mul_le_mul
      (Real.rpow_le_rpow hu huv hθ.le)
      (Real.rpow_le_rpow hu huab (sub_pos.mpr hθ1).le)
      (Real.rpow_nonneg hu _) (Real.rpow_nonneg (hu.trans huv) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_add_le_add_rpow ha hb (sub_pos.mpr hθ1).le (by linarith))
      (Real.rpow_nonneg (hu.trans huv) _)

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hn : ∀ t > 0, ∀ x z, 0 ≤ p t x z)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))

include hr hq hc hC hn hlower hupper in
/-- Actual uniform increments and the original heat bounds give the exact two-time estimate. -/
theorem bound_fixed (A : ℝ) (hA : 0 < A)
    (huniform : ∀ s t, 0 < s → s ≤ t → ∀ x z,
      |p t x z - p s x z| ≤ A * ((t - s) / s) * s ^ (-r))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (s t : ℝ)
    (hs : 0 < s) (hst : s ≤ t) (hts : t ≤ 2*s) (x z : X) :
    |p t x z - p s x z| ≤ coefficient r q c C A θ * ((t - s) / s) ^ θ *
      (p (HeatKernelFractionalPower.dilation q c C θ * t) x z +
        p (HeatKernelFractionalPower.dilation q c C θ * s) x z) := by
  let B := HeatKernelFractionalPower.coefficient r q c C θ
  let d := HeatKernelFractionalPower.dilation q c C θ
  have hB := HeatKernelFractionalPower.coefficient_pos r q c C θ hc hC hθ1
  have hd := HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1
  have hpower := HeatKernelFractionalPower.bound_fixed
    p r dw q c C hq hc hC hn hlower hupper θ hθ1
  have ht : 0 < t := hs.trans_le hst
  have hδ : 0 ≤ (t - s) / s := div_nonneg (sub_nonneg.mpr hst) hs.le
  have hsPow : 0 < s ^ (θ * r) := Real.rpow_pos_of_pos hs _
  have hratio : t ^ (θ * r) ≤ (2 : ℝ) ^ (θ * r) * s ^ (θ * r) := by
    simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le] using
      Real.rpow_le_rpow ht.le hts (mul_nonneg hθ.le hr)
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ (θ * r) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hθ.le hr)
  have hnonneg : 0 ≤ p (d * t) x z := hn _ (mul_pos (by linarith) ht) x z
  have hnonneg' : 0 ≤ p (d * s) x z := hn _ (mul_pos (by linarith) hs) x z
  have hsum : |p t x z - p s x z| ≤ p t x z + p s x z :=
    abs_sub_le_iff.mpr ⟨by linarith [hn t ht x z, hn s hs x z],
      by linarith [hn t ht x z, hn s hs x z]⟩
  have hi := interpolate _ _ _ _ θ (abs_nonneg _) (hn t ht x z) (hn s hs x z)
    hθ hθ1 (huniform s t hs hst x z) hsum
  have hpowers : p t x z ^ (1 - θ) + p s x z ^ (1 - θ) ≤
      B * ((2 : ℝ) ^ (θ * r) * s ^ (θ * r)) *
        (p (d * t) x z + p (d * s) x z) := by
    calc
      _ ≤ B * t ^ (θ * r) * p (d * t) x z +
          B * s ^ (θ * r) * p (d * s) x z :=
        add_le_add (hpower t ht x z) (hpower s hs x z)
      _ ≤ B * ((2 : ℝ) ^ (θ * r) * s ^ (θ * r)) * p (d * t) x z +
          B * ((2 : ℝ) ^ (θ * r) * s ^ (θ * r)) * p (d * s) x z := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio hB.le) hnonneg
        · apply mul_le_mul_of_nonneg_right _ hnonneg'
          apply mul_le_mul_of_nonneg_left _ hB.le
          exact le_mul_of_one_le_left hsPow.le htwo
      _ = _ := by ring
  calc
    _ ≤ (A * ((t - s) / s) * s ^ (-r)) ^ θ *
        (p t x z ^ (1 - θ) + p s x z ^ (1 - θ)) := hi
    _ ≤ (A * ((t - s) / s) * s ^ (-r)) ^ θ *
        (B * ((2 : ℝ) ^ (θ * r) * s ^ (θ * r)) *
          (p (d * t) x z + p (d * s) x z)) :=
      mul_le_mul_of_nonneg_left hpowers (Real.rpow_nonneg
        (mul_nonneg (mul_nonneg hA.le hδ) (Real.rpow_nonneg hs.le _)) _)
    _ = _ := by
      rw [Real.mul_rpow (mul_nonneg hA.le hδ) (Real.rpow_nonneg hs.le _),
        Real.mul_rpow hA.le hδ, ← Real.rpow_mul hs.le]
      have he : s ^ (-r * θ) * s ^ (θ * r) = 1 := by
        rw [← Real.rpow_add hs]
        exact (congrArg (fun e : ℝ ↦ s ^ e)
          (show -r * θ + θ * r = 0 by ring)).trans (Real.rpow_zero s)
      change _ = (A^θ * B * (2:ℝ)^(θ*r)) * _ * _
      calc
        _ = (A ^ θ * B * 2 ^ (θ * r) * ((t - s) / s) ^ θ *
          (p (d * t) x z + p (d * s) x z)) *
            (s ^ (-r * θ) * s ^ (θ * r)) := by ring
        _ = _ := by rw [he, mul_one]

include hr hq hc hC hn hlower hupper in
/-- The original existence form of the two-time estimate. -/
theorem bound (A : ℝ) (hA : 0 < A)
    (huniform : ∀ s t, 0 < s → s ≤ t → ∀ x z,
      |p t x z - p s x z| ≤ A * ((t - s) / s) * s ^ (-r))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℝ, 1 ≤ d ∧ ∀ s t,
      0 < s → s ≤ t → t ≤ 2 * s → ∀ x z,
      |p t x z - p s x z| ≤ K * ((t - s) / s) ^ θ *
        (p (d * t) x z + p (d * s) x z) :=
  ⟨coefficient r q c C A θ, coefficient_pos r q c C A θ hc hC hA hθ1,
    HeatKernelFractionalPower.dilation q c C θ,
    HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1,
    bound_fixed p r dw q c C hr hq hc hC hn hlower hupper A hA huniform θ hθ hθ1⟩

end BCCK.HeatWeightedTimeIncrement

namespace BCCK.SourceHeatWeightedTimeIncrement

def coefficient (r q c C θ : ℝ) : ℝ :=
  HeatWeightedTimeIncrement.coefficient r q c C (HeatKernelDerivativeBounds.coefficient r C) θ

theorem coefficient_pos (r q c C θ : ℝ) (hc : 0 < c) (hC : 0 < C) (hθ : θ < 1) :
    0 < coefficient r q c C θ :=
  HeatWeightedTimeIncrement.coefficient_pos r q c C _ θ hc hC
    (HeatKernelDerivativeBounds.coefficient_pos r C) hθ

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

include k hr hq hc hC hlower hupper s in
/-- Original source objects derive weighted time increments from the proved derivative. -/
theorem bound_fixed (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) (x z : X) :
    |p b x z - p a x z| ≤ coefficient r q c C θ * ((b - a) / a) ^ θ *
      (p (HeatKernelFractionalPower.dilation q c C θ * b) x z +
        p (HeatKernelFractionalPower.dilation q c C θ * a) x z) := by
  have hu : ∀ t > 0, ∀ x z, p t x z ≤ C * t ^ (-r) := by
    intro t ht x z
    calc
      _ ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)) := hupper t ht x z
      _ ≤ C * t ^ (-r) * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hc.le (Real.rpow_nonneg
            (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _))))
        (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))
      _ = _ := mul_one _
  have hco := SourceHeatGeneratorIdentification.orbitContinuous μ p
    k.measurable k.nonneg k.mass k.symmetric r C hu s
  exact HeatWeightedTimeIncrement.bound_fixed p r dw q c C hr hq hc hC k.nonneg hlower hupper
    (HeatKernelDerivativeBounds.coefficient r C) (HeatKernelDerivativeBounds.coefficient_pos r C)
    (HeatKernelTimeIncrement.bound μ p k.measurable k.nonneg k.mass k.symmetric r C hu hco
      k.chapman hr) θ hθ hθ1 a b ha hab hb x z

include k hr hq hc hC hlower hupper s in
/-- The original existence form of the source weighted time estimate. -/
theorem bound (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℝ, 1 ≤ d ∧ ∀ a b,
      0 < a → a ≤ b → b ≤ 2 * a → ∀ x z,
      |p b x z - p a x z| ≤ K * ((b - a) / a) ^ θ *
        (p (d * b) x z + p (d * a) x z) :=
  ⟨coefficient r q c C θ, coefficient_pos r q c C θ hc hC hθ1,
    HeatKernelFractionalPower.dilation q c C θ,
    HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1,
    bound_fixed μ p k r dw q c C hr hq hc hC hlower hupper s θ hθ hθ1⟩

end BCCK.SourceHeatWeightedTimeIncrement
