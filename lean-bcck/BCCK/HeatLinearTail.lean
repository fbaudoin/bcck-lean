module
public import BCCK.HeatTailDilation

/-! # The original dilated heat kernel has an arbitrarily fast linear-radius tail -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.HeatLinearTail

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (hm : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)

/-- Exact source power simplification for a radius proportional to time. -/
theorem exponent (w σ t R : ℝ) (hw : 1 < w) (hσ : 0 < σ) (ht : 0 < t) (hR : 0 < R) :
    ((R*t)^w/(σ*t))^(1/(w-1)) = (R^w/σ)^(1/(w-1))*t := by
  have hw0 := sub_pos.mpr hw
  have he : (R*t)^w/(σ*t) = (R^w/σ)*t^(w-1) := by
    rw [Real.mul_rpow hR.le ht.le,Real.rpow_sub ht,Real.rpow_one]
    field_simp
  rw [he,Real.mul_rpow (by positivity : 0 ≤ R^w/σ) (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul ht.le, mul_one_div_cancel hw0.ne',Real.rpow_one]

include hdw hc hC hl hu hm in
/-- The original heat tail outside a sufficiently fast growing ball has the specified exponential rate. -/
theorem exists_tail (σ : ℝ) (hσ : 0 < σ) (E : ℝ) :
    ∃ R > 0, ∃ A > 0, ∀ t > 0, ∀ x : X,
      (∫⁻ y in (Metric.ball x (R*t))ᶜ, ENNReal.ofReal (p (σ*t) x y) ∂μ) ≤
        ENNReal.ofReal (A*Real.exp (-E*t)) := by
  let q := 1/(dw-1)
  have hq : 0 < q := one_div_pos.mpr (sub_pos.mpr hdw)
  have hwd : 0 < dw := zero_lt_one.trans hdw
  have hRate : Tendsto (fun R : ℝ ↦ ((c/2)/σ^q)*R^(dw*q)) atTop atTop :=
    (tendsto_rpow_atTop (mul_pos hwd hq)).const_mul_atTop
      (div_pos (half_pos hc) (Real.rpow_pos_of_pos hσ _))
  obtain ⟨R,hR,hLarge⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (hRate.eventually (eventually_ge_atTop E))).exists
  have hLarge' : E ≤ (c/2)*(R^dw/σ)^q := by
    rw [Real.div_rpow (Real.rpow_nonneg hR.le _) hσ.le,← Real.rpow_mul hR.le]
    convert hLarge using 1
    ring
  let A := HeatTailDilation.prefactor r q c C
  have hA : 0 < A := HeatTailDilation.prefactor_pos r hc hC
  refine ⟨R,hR,A,hA,?_⟩
  intro t ht x
  have ht' : 0 < σ*t := mul_pos hσ ht
  have hn : ∀ y, 0 ≤ p (σ*t) x y :=
    HeatTailDilation.heat_nonneg p r dw c C hc hl _ ht' x
  have hi := HeatTailDilation.row_integrable p μ hm (σ*t) ht' x
  have hTail := HeatTailDilation.tail_le p r dw c C hdw hc hC hl hu μ hm
    (R*t) (σ*t) (mul_pos hR ht) ht' x
  have hpow := exponent dw σ t R hdw hσ ht hR
  rw [hpow] at hTail
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
  apply ENNReal.ofReal_le_ofReal
  apply hTail.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hA.le
  linarith only [mul_le_mul_of_nonneg_right hLarge' ht.le]
end BCCK.HeatLinearTail
