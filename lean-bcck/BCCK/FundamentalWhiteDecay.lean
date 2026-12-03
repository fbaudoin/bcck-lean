module
public import BCCK.FundamentalWhiteEnergy
public import BCCK.FundamentalPathComparison
public import BCCK.SourceHeatKernelProperties

/-! # Endpoint decay of actual white fundamental energies on the original measure -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace BCCK.FundamentalWhiteDecay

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
local notation "W" => WhiteHeatChainMeasure.tuple μ

omit [MetricSpace X] [SigmaFinite μ] in
include heat in
/-- One fixed time dilation preserves the exact source heat identities. -/
theorem dilated_properties (d : ℝ) (hd : 0 < d) :
    SourceHeatKernelProperties.Properties μ (fun t ↦ p (d*t)) where
  measurable := heat.measurable.comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  nonneg t ht := heat.nonneg (d*t) (mul_pos hd ht)
  symmetric t := heat.symmetric (d*t)
  mass t ht := heat.mass (d*t) (mul_pos hd ht)
  chapman s hs t ht x y := by
    simpa only [mul_add] using heat.chapman (d*s) (mul_pos hd hs) (d*t) (mul_pos hd ht) x y

omit [SigmaFinite μ] in
include heat hdw hc hC hl hu in
/-- The squared source chain decays with the genuine endpoint profile before integration. -/
theorem square_le (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) (w : Fin n → ℝ × X) :
    FundamentalKernel.ordered p β T x y w ^ 2 ≤
      ((C*B)^(n+1)*Real.exp (-(c/2*(dist x y^dw/T)^q)))^2 *
        FundamentalKernel.ordered pp β T x y w ^ 2 := by
  classical
  by_cases hw : HeatChaosKernel.chronological (fun i ↦ (w i).1) T
  · simp only [FundamentalKernel.ordered,ite_eq_left hw]
    have h := FundamentalPathComparison.pathProduct_le p r dw c C hdw hc hC hl hu heat.symmetric T hT x y w hw
    have hn : 0 ≤ FundamentalKernel.pathProduct p T x y w := by
      unfold FundamentalKernel.pathProduct
      apply Finset.prod_nonneg
      intro i _
      exact heat.nonneg _ (sub_pos.mpr ((FundamentalPathComparison.endpoint_times_strict T hT x y w hw)
        Fin.castSucc_lt_succ)) _ _
    have hh := pow_le_pow_left₀ hn h 2
    rw [mul_pow] at hh
    rw [mul_pow, mul_pow]
    calc
      _ ≤ (β^n)^2 * (((C*B)^(n+1)*Real.exp (-(c/2*(dist x y^dw/T)^q)))^2 *
        FundamentalKernel.pathProduct pp T x y w ^ 2) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg (β^n))
      _ = _ := by ring
  · simp [FundamentalKernel.ordered,hw]

omit [SigmaFinite μ] in
include heat hdw hc hC hl hu in
/-- The full ordered energy inherits the endpoint square with the same dilated coefficients. -/
theorem energy_le_dilated (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    FundamentalWhiteEnergy.energy μ p β n T x y ≤
      ENNReal.ofReal (((C*B)^(n+1)*Real.exp (-(c/2*(dist x y^dw/T)^q)))^2) *
        FundamentalWhiteEnergy.energy μ pp β n T x y := by
  unfold FundamentalWhiteEnergy.energy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro w
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [FundamentalKernel.ordered_eq_chain] using
    square_le μ p heat β r dw c C hdw hc hC hl hu n T hT x y w

end BCCK.FundamentalWhiteDecay
