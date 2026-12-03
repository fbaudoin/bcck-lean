module
public import BCCK.RieszBallPotential
public import BCCK.Parameters

/-! # Positive-order source ball-test estimates on the original measure

Source eq:ball-test-estimates: actual full admissibility, every-row absolute
convergence, literal G_(2α) potential bounds, and actual W^(-α) covariance norm.
Constants precede the ball center and radius. No diagonal covariance bound is imposed.
-/

@[expose] public section
open MeasureTheory Set Metric Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace BCCK.RieszBallTest
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SigmaFinite μ] (dh dw cv CV : ℝ)
  (hdh : 0 < dh) (hdw : 1 < dw) (hcv : 0 < cv) (hCV : 0 < CV)
  (hlower : ∀ x : X, ∀ r > 0, ENNReal.ofReal (cv*r^dh) ≤ μ (ball x r))
  (hupper : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (CV*r^dh))
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y=p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z*p t z y) μ ∧
      (∫ z, p s x z*p t z y ∂μ)=p (s+t) x y)
  (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c*(t^(-dh/dw)*
    Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1))))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*(t^(-dh/dw)*
    Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1))))))
  (α : ℝ) (hα : 0 < α) (h2α : 2*α < dh/dw)

local notation "K" => RieszKernel.kernel (2*α) p
local notation "f" => fun (x : X) (r : ℝ) ↦ Set.indicator (ball x r) (fun _ ↦ (1:ℝ))
local notation "V" => fun x r ↦ AdmissiblePotential.potential μ K (f x r)

include hdh hdw hcv hCV hlower hupper hn hmass hsym hCK hc hC hl hu hα h2α in
/-- Literal source positive-order indicator potential and actual covariance norm,
with structural constants chosen before the ball center and radius. -/
theorem positive : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x r, 0 < r →
    ∃ hf : AdmissibleTests.Admissible μ (RieszKernel.kernel α p) (f x r),
      (∀ z, Integrable (fun y ↦ (K z y).toReal*(f x r) y) μ) ∧
      (∀ z ∈ ball x r, a*r^(2*α*dw) ≤ V x r z) ∧
      (∀ z, V x r z ≤ b*r^(2*α*dw)) ∧
      ‖RieszSobolev.embed μ α p hp ⟨f x r,hf⟩‖^2 ≤ b*r^(dh+2*α*dw) := by
  have hdw0 : 0 < dw := zero_lt_one.trans hdw
  have hγ : 0 < 2*α := mul_pos two_pos hα
  have he : 2*α*dw-dh < 0 := sub_neg.mpr ((lt_div_iff₀ hdw0).mp h2α)
  obtain ⟨A,B,hA,hB,hR⟩ := RieszKernel.two_sided p hp dh dw (2*α) c C
    hdw hγ h2α hc hC hl hu
  have hu' : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-(dh/dw)) := by
    intro t ht x y
    have h := hu t ht x y
    have hE : Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (Real.rpow_nonneg
        (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _)))
    have hh := mul_le_mul_of_nonneg_left hE
      (mul_nonneg hC.le (Real.rpow_nonneg ht.le (-dh/dw)))
    calc
      p t x y ≤ C*(t^(-dh/dw)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1))))) := h
      _ ≤ C*t^(-dh/dw) := by nlinarith
      _ = C*t^(-(dh/dw)) := by rw [neg_div]
  let U := (Real.Gamma (2*α))⁻¹*(1/(2*α)+C*CV/(dh/dw-2*α))
  have hU : 0 < U := mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hγ))
    (add_pos (one_div_pos.mpr hγ) (div_pos (mul_pos hC hCV) (sub_pos.mpr h2α)))
  let a := A*2^(2*α*dw-dh)*cv
  let b := U*(1+CV)
  have ha : 0 < a := mul_pos (mul_pos hA (Real.rpow_pos_of_pos two_pos _)) hcv
  have hb : 0 < b := mul_pos hU (by positivity)
  refine ⟨a,b,ha,hb,?_⟩
  intro x r hr
  have hfin : μ (ball x r) ≠ ⊤ := (hupper x r hr).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hf := RieszProductCutoffs.admissible_indicator μ p hp hn hmass (dh/dw) C hu' hsym hCK
    α hα h2α (ball x r) measurableSet_ball hfin
  have hPower : 0 ≤ U*r^((2*α)*dw) := mul_nonneg hU.le (Real.rpow_nonneg hr.le _)
  have hρ : (dh/dw)*dw=dh := div_mul_cancel₀ dh hdw0.ne'
  have hUp (z : X) : (∫⁻ y in ball x r, K z y ∂μ) ≤ ENNReal.ofReal (U*r^(2*α*dw)) := by
    rw [← RieszBallPotential.absolute_indicator_eq μ K (ball x r) measurableSet_ball z]
    exact RieszBallPotential.upper μ dh CV hupper p hp hn hmass (dh/dw) C dw (2*α) hC hu'
      hγ h2α hρ hCV x r hr z
  have hPot (z : X) : V x r z = (∫⁻ y in ball x r, K z y ∂μ).toReal :=
    RieszBallPotential.signed_indicator_eq μ K (RieszKernel.measurable (2*α) p hp)
      (ball x r) measurableSet_ball z ((hUp z).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hf,?_,?_,?_,?_⟩
  · intro z
    apply AdmissiblePotential.integrable_row μ (RieszKernel.measurable (2*α) p hp)
      (measurable_const.indicator measurableSet_ball)
    rw [RieszBallPotential.absolute_indicator_eq μ K (ball x r) measurableSet_ball z]
    exact (hUp z).trans_lt ENNReal.ofReal_lt_top
  · intro z hz
    have hL := RieszBallPotential.lower μ dh CV hdh hupper K A (2*α*dw-dh) hA he
      (fun z y hne ↦ (hR z y hne).1) cv hlower x r hr z hz
    have hL' := ENNReal.toReal_mono ((hUp z).trans_lt ENNReal.ofReal_lt_top).ne hL
    rw [← hPot] at hL'
    have hpow : 2*α*dw-dh+dh=2*α*dw := by ring
    simpa only [hpow,ENNReal.toReal_ofReal (mul_nonneg ha.le (Real.rpow_nonneg hr.le _)),a]
      using hL'
  · intro z
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUp z)
    rw [← hPot,ENNReal.toReal_ofReal hPower] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [b]; nlinarith)
      (Real.rpow_nonneg hr.le _))
  · have hVbound (z : X) : V x r z ≤ U*r^(2*α*dw) := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUp z)
      rwa [← hPot,ENNReal.toReal_ofReal hPower] at hh
    have hNorm := RieszBallPotential.norm_indicator_bound μ p hp α hα hn hsym hCK
      (ball x r) measurableSet_ball hfin hf (U*r^(2*α*dw)) hVbound
    have hVol := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hupper x r hr)
    rw [ENNReal.toReal_ofReal (mul_nonneg hCV.le (Real.rpow_nonneg hr.le _))] at hVol
    have hh := hNorm.trans (mul_le_mul_of_nonneg_left hVol hPower)
    have hEq : U*r^(2*α*dw)*(CV*r^dh) = (U*CV)*r^(dh+2*α*dw) := by
      rw [Real.rpow_add hr]
      ring
    rw [hEq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [b]; nlinarith)
      (Real.rpow_nonneg hr.le _))

omit [SigmaFinite μ] in
include hdh hdw hcv hCV hlower hupper hn hmass hsym hCK hc hC hl hu hα in
/-- Exact positive admissible source parameters on the original Ahlfors measure,
with sigma-finiteness constructed rather than imposed as a further source premise. -/
theorem of_ahlfors (o : X) (hAdm : Parameters.Admissible dh dw α) :
    letI : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hupper
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x r, 0 < r →
      ∃ hf : AdmissibleTests.Admissible μ (RieszKernel.kernel α p) (f x r),
        (∀ z, Integrable (fun y ↦ (K z y).toReal*(f x r) y) μ) ∧
        (∀ z ∈ ball x r, a*r^(2*α*dw) ≤ V x r z) ∧
        (∀ z, V x r z ≤ b*r^(2*α*dw)) ∧
        ‖RieszSobolev.embed μ α p hp ⟨f x r,hf⟩‖^2 ≤ b*r^(dh+2*α*dw) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hupper
  have h2 := ((Parameters.admissible_iff (zero_lt_one.trans hdw)).mp hAdm).2.1
  exact positive μ dh dw cv CV hdh hdw hcv hCV hlower hupper p hp hn hmass hsym hCK
    c C hc hC hl hu α hα h2
end BCCK.RieszBallTest
