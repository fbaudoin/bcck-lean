module

public import BCCK.HeatKernelDerivativeBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Original uniform positive-time heat increments

The actual original pointwise derivative bound controls finite time increments.
The constant is structural, and the comparison is valid on all 0<s≤t, before
any later interpolation with two separate dilated heat kernels.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.HeatKernelTimeIncrement

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)



include hp hn hmass hsym hu hc hCK in
/-- The proved source derivative gives the original uniform nearby-time increment estimate. -/
theorem bound (hr : 0 ≤ r) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (x z : X) :
    |p t x z - p s x z| ≤
      HeatKernelDerivativeBounds.coefficient r C * ((t - s) / s) * s ^ (-r) := by
  have hdiff : ∀ u ∈ Icc s t, HasDerivWithinAt (fun v : ℝ ↦ p v x z)
      (deriv (fun v : ℝ ↦ p v x z) u) (Icc s t) u := by
    intro u hu'
    have hu0 : 0 < u := hs.trans_le hu'.1
    have hd := HeatKernelTimeDerivative.hasDerivAt_kernel μ p hp hn hmass hsym r C hu hc hCK
      (u / 4) (div_pos hu0 (by norm_num)) x z u (by linarith)
    exact hd.differentiableAt.hasDerivAt.hasDerivWithinAt
  have hderiv : ∀ u ∈ Ico s t, ‖deriv (fun v : ℝ ↦ p v x z) u‖ ≤
      HeatKernelDerivativeBounds.coefficient r C * s ^ (-1 - r) := by
    intro u hu'
    rw [Real.norm_eq_abs]
    exact (HeatKernelDerivativeBounds.derivative_power_bound μ p hp hn hmass hsym r C hu hc hCK
      u (hs.trans_le hu'.1) x z).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs hu'.1 (by linarith))
        (HeatKernelDerivativeBounds.coefficient_pos r C).le)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' hdiff hderiv t (right_mem_Icc.mpr hst)
  rw [Real.norm_eq_abs] at hb
  calc
    _ ≤ HeatKernelDerivativeBounds.coefficient r C * s ^ (-1 - r) * (t - s) := hb
    _ = _ := by
      rw [show -1 - r = (-1 : ℝ) + (-r) by ring, Real.rpow_add hs,
        Real.rpow_neg_one, div_eq_mul_inv]
      ring

end BCCK.HeatKernelTimeIncrement

namespace BCCK.SourceHeatKernelTimeIncrement

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "hc" => SourceHeatGeneratorIdentification.orbitContinuous μ p
  k.measurable k.nonneg k.mass k.symmetric r C hu s

include k hu s in
/-- Given original source objects derive this estimate with no supplied increment premise. -/
theorem uniform_bound (hr : 0 ≤ r) : ∃ A : ℝ, 0 < A ∧ ∀ a b : ℝ,
    0 < a → a ≤ b → ∀ x z, |p b x z - p a x z| ≤ A * ((b - a) / a) * a ^ (-r) :=
  ⟨HeatKernelDerivativeBounds.coefficient r C, HeatKernelDerivativeBounds.coefficient_pos r C,
    fun a b ha hab x z ↦ HeatKernelTimeIncrement.bound μ p
      k.measurable k.nonneg k.mass k.symmetric r C hu hc k.chapman hr a b ha hab x z⟩

end BCCK.SourceHeatKernelTimeIncrement
