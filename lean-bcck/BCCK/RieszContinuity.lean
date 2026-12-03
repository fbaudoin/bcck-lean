module

public import BCCK.RieszKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Off-diagonal continuity of the Riesz kernel

A neighborhood with a positive lower bound on endpoint distance supplies one
integrable sub-Gaussian majorant. Dominated convergence then gives the genuine
continuity statement in BCCK's Riesz-kernel lemma.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace BCCK.RieszContinuity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The normalized real Riesz integral is continuous at every pair of distinct endpoints. -/
theorem continuousAt_integral (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (hcont : ∀ t > 0, Continuous (fun z : X × X ↦ p t z.1 z.2))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (dh dw γ c C : ℝ) (hdw : 1 < dw) (hγ : 0 < γ) (hγr : γ < dh / dw)
    (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ t > 0, ∀ x y : X, p t x y ≤ C * (t ^ (-dh / dw) *
      Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1))))))
    (z₀ : X × X) (hz : z₀.1 ≠ z₀.2) :
    ContinuousAt (fun z : X × X ↦ (Real.Gamma γ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * p t z.1 z.2) z₀ := by
  let D := dist z₀.1 z₀.2 / 2
  have hD : 0 < D := half_pos (dist_pos.mpr hz)
  have hq : 0 ≤ 1 / (dw - 1) := (one_div_pos.mpr (sub_pos.mpr hdw)).le
  have hdist : ∀ᶠ z : X × X in 𝓝 z₀, D < dist z.1 z.2 :=
    (continuous_fst.dist continuous_snd).continuousAt.eventually
      (Ioi_mem_nhds (half_lt_self (dist_pos.mpr hz)))
  have hi := (RieszScalarIntegral.integrable_subGaussian dh dw γ c D hdw hγ hγr hc hD).const_mul C
  apply continuousAt_const.mul
  apply continuousAt_of_dominated (bound := fun t : ℝ ↦ C *
    (t ^ (γ - 1) * (t ^ (-dh / dw) *
      Real.exp (-(c * (D ^ dw / t) ^ (1 / (dw - 1))))))) ?_ ?_ hi ?_
  · apply Eventually.of_forall
    intro z
    exact ((measurable_id.pow_const (γ - 1)).mul
      (hp.comp (measurable_id.prodMk
        (measurable_const : Measurable (fun _ : ℝ ↦ z))))).aestronglyMeasurable
  · filter_upwards [hdist] with z hzd
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hbase : D ^ dw / t ≤ dist z.1 z.2 ^ dw / t :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hD.le hzd.le (by linarith : 0 ≤ dw)) ht.le
    have hpow := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hD.le _) ht.le) hbase hq
    have hexp := Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left hpow hc.le))
    have hheat := (hu t ht z.1 z.2).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.le _)) hC.le)
    have h := mul_le_mul_of_nonneg_left hheat (Real.rpow_nonneg ht.le (γ - 1))
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (hn t ht z.1 z.2))]
    convert h using 1; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact continuousAt_const.mul (hcont t ht).continuousAt

/-- The genuine extended Riesz kernel is continuous off the diagonal. -/
theorem continuousAt_kernel (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (hcont : ∀ t > 0, Continuous (fun z : X × X ↦ p t z.1 z.2))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (dh dw γ c C : ℝ) (hdw : 1 < dw) (hγ : 0 < γ) (hγr : γ < dh / dw)
    (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ t > 0, ∀ x y : X, p t x y ≤ C * (t ^ (-dh / dw) *
      Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1))))))
    (z₀ : X × X) (hz : z₀.1 ≠ z₀.2) :
    ContinuousAt (Function.uncurry (RieszKernel.kernel γ p)) z₀ := by
  have hreal := continuousAt_integral p hp hcont hn dh dw γ c C hdw hγ hγr hc hC hu z₀ hz
  have hof := ENNReal.continuous_ofReal.continuousAt.comp hreal
  apply hof.congr
  have hne : ∀ᶠ z : X × X in 𝓝 z₀, z.1 ≠ z.2 :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hz
  filter_upwards [hne] with z hz'
  have hm : Measurable (fun t ↦ p t z.1 z.2) :=
    hp.comp (measurable_id.prodMk
      (measurable_const : Measurable (fun _ : ℝ ↦ z)))
  have hi := RieszKernel.integrable_weighted dh dw γ c C (dist z.1 z.2)
    (fun t ↦ p t z.1 z.2) hdw hγ hγr hc (dist_pos.mpr hz') hm
    (fun t ht ↦ hn t ht z.1 z.2) (fun t ht ↦ hu t ht z.1 z.2)
  exact (RieszKernel.eq_of_integrable γ hγ p z.1 z.2 hi
    (fun t ht ↦ hn t ht z.1 z.2)).symm

end BCCK.RieszContinuity
