module
public import BCCK.FundamentalWhiteDecay
public import BCCK.FundamentalColoredEnergy
public import BCCK.RieszTimeDilation
public import BCCK.CovarianceFactorScale

/-! # Actual colored endpoint decay with the same original extended Riesz factor -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalColoredDecay

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))

local notation "q" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale q (c/2) C
local notation "B" => HeatProfileDilation.constant r q (c/2) c C
local notation "pp" => (fun t ↦ p (σ*t))

include heat in
omit [MetricSpace X] [SigmaFinite μ] in
theorem kernel_eq_reverse_dilation (d : ℝ) (hd : 0 < d) (γ : ℝ) :
    RieszKernel.kernel γ p = fun x y ↦
      ENNReal.ofReal (d^γ)*RieszKernel.kernel γ (fun t ↦ p (d*t)) x y := by
  have hp' : Measurable (fun a : ℝ × (X × X) ↦ p (d*a.1) a.2.1 a.2.2) :=
    heat.measurable.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  funext x y
  have h := RieszTimeDilation.kernel_eq (fun t ↦ p (d*t)) hp' γ d⁻¹ (inv_pos.mpr hd) x y
  have he : (fun t ↦ p (d*(d⁻¹*t))) = p := by
    funext t
    rw [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
  rw [he,Real.inv_rpow hd.le,Real.rpow_neg hd.le,inv_inv] at h
  exact h

omit [SigmaFinite μ] in
include heat hdw hc hC hl hu in
/-- Endpoint action survives the original singular paired-space energy and exact factor dilation. -/
theorem energy_le_dilated (γ : ℝ) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    FundamentalColoredHalf.energy μ p β (K := RieszKernel.kernel γ p) n T x y ≤
      ENNReal.ofReal (((C*B)^(n+1)*Real.exp (-(c/2*(dist x y^dw/T)^q)))^2) *
      ((ENNReal.ofReal (σ^γ))^n*(ENNReal.ofReal (σ^γ))^n) *
      FundamentalColoredHalf.energy μ pp β (K := RieszKernel.kernel γ pp) n T x y := by
  let A := (C*B)^(n+1)*Real.exp (-(c/2*(dist x y^dw/T)^q))
  let KK := RieszKernel.kernel γ p
  have hd : 0 < σ := HeatProfileDilation.scale_pos q (c/2) C (half_pos hc) hC
  have hA : 0 ≤ A := by
    dsimp [A]
    unfold HeatProfileDilation.constant
    positivity
  have hcomp : FundamentalColoredHalf.energy μ p β (K := KK) n T x y ≤
      ENNReal.ofReal (A^2) * FundamentalColoredHalf.energy μ pp β (K := KK) n T x y := by
    unfold FundamentalColoredHalf.energy ColoredHeatChainMeasure.energy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro s
    let f := fun w : Fin n → X ↦ ColoredHeatChainMeasure.separatedChain p
      (fun t z ↦ p t z y) β n T x (s,w)
    let g := fun w : Fin n → X ↦ ColoredHeatChainMeasure.separatedChain pp
      (fun t z ↦ pp t z y) β n T x (s,w)
    change AdmissibleTests.energy _ _ f ≤ ENNReal.ofReal (A^2)*AdmissibleTests.energy _ _ g
    have hb (w : Fin n → X) : |f w| ≤ |(A • g) w| := by
      have he := FundamentalWhiteDecay.square_le μ p heat β r dw c C hdw hc hC hl hu
        n T hT x y (fun i ↦ (s i,w i))
      simp only [FundamentalKernel.ordered_eq_chain] at he
      apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      rw [sq_abs,sq_abs,Pi.smul_apply,smul_eq_mul,mul_pow]
      exact he
    refine (AdmissibleTests.energy_mono _ hb).trans_eq ?_
    rw [AdmissibleTests.energy_smul,abs_of_nonneg hA, ← ENNReal.ofReal_pow hA]
  have hK := kernel_eq_reverse_dilation μ p heat σ hd γ
  calc
    _ ≤ ENNReal.ofReal (A^2)*FundamentalColoredHalf.energy μ pp β (K := KK) n T x y := hcomp
    _ = _ := by
      dsimp only [KK]
      conv_lhs => rw [hK,CovarianceFactorScale.endpoint_energy μ _ _ ENNReal.ofReal_ne_top]
      dsimp only [A]
      ac_rfl

end BCCK.FundamentalColoredDecay
