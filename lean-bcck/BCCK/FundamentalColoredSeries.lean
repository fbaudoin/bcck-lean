module
public import BCCK.FundamentalColoredWiener
public import BCCK.GeometricChaosLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Summable genuine colored endpoint chaos moments -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.FundamentalColoredSeries
open MeasureTheory Filter FundamentalColoredWiener
open scoped ENNReal Topology
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "wexp" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale wexp (c/2) C
local notation "B" => HeatProfileDilation.constant r wexp (c/2) c C
local notation "Cσ" => C*σ^(-r)
local notation "Q" => (fun ρ : ℝ ↦ (C*B)^2*(σ^γ)^2*(2*2^(2*r)*ColoredHeatChainEnergy.lagConstant γ r Cσ ρ β))
local notation "Z" => (fun t (x y : X) ↦ Cσ*(C*B)*t^(-r)*Real.exp (-(c/2*(dist x y^dw/t)^wexp)))
local notation "K" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD
  (FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu)
local notation "I" => term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis

omit [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω] [SigmaFinite μ] [P.IsComplete] in
include hD in
/-- The geometric factor tends to zero under the genuine positive Riesz time order. -/
theorem tendsto_ratio (q : ℝ) :
    Tendsto (fun ρ ↦ (q-1)*Q ρ) atTop (𝓝 0) := by
  let A := (q-1)*(C*B)^2*(σ^γ)^2*(2*2^(2*r))*
    (β^2*HeatExponentialEnergy.coefficient γ r Cσ)*Real.Gamma (2*γ-r+1)
  have h := (tendsto_rpow_neg_atTop (show 0 < 2*γ-r+1 by linarith)).const_mul A
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ρ hρ
  unfold ColoredHeatChainEnergy.lagConstant
  have hrw : (1/ρ)^(2*γ-r+1) = ρ^(-(2*γ-r+1)) := by
    rw [one_div,Real.inv_rpow hρ.le,Real.rpow_neg hρ.le]
  rw [hrw]
  dsimp [A]
  ring

set_option maxHeartbeats 1800000 in
include hdw hl in
/-- The literal source colored endpoint coefficients have their actual all-order summable moment bound. -/
theorem summable_norm (q : ℝ) (_hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ x y,
      (∀ n, MemLp (I n t ht x y) (ENNReal.ofReal q) P) ∧
      Summable (fun n ↦ lpNorm (I n t ht x y) (ENNReal.ofReal q) P) ∧
      (∑' n, lpNorm (I n t ht x y) (ENNReal.ofReal q) P) ≤
        A * Real.exp (E*t) * p (σ*t) x y := by
  let q' := max q 2
  have hq2 : 2 ≤ q' := le_max_right _ _
  have hqq : ENNReal.ofReal q ≤ ENNReal.ofReal q' := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨ρ,hρ,hratio⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (q'-1)*Q ρ < 1 := by
    have h := tendsto_ratio (β := β) (r := r) (dw := dw) (c := c) (C := C) (γ := γ) hD q'
    exact ((eventually_gt_atTop (0:ℝ)).and (h.eventually (gt_mem_nhds zero_lt_one))).exists
  have hσ : 0 < σ := HeatProfileDilation.scale_pos wexp (c/2) C (half_pos hc) hC
  have hB : 0 < B := HeatProfileDilation.constant_pos r wexp (c/2) c C (half_pos hc) hc hC
  have hCσ : 0 < Cσ := mul_pos hC (Real.rpow_pos_of_pos hσ _)
  have hQ : 0 ≤ Q ρ := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (by positivity)
      (ColoredHeatChainEnergy.lagConstant_nonneg r Cσ γ hγ h2γr hCσ.le β ρ hρ hD))
  let a := Real.sqrt ((q'-1)*Q ρ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hratio)
  have hgeom := summable_geometric_of_lt_one ha ha1
  have hsum : 0 < ∑' n : ℕ, a^n := by
    have h := Summable.le_tsum hgeom 0 (fun i _ ↦ pow_nonneg ha i)
    simp only [pow_zero] at h
    exact zero_lt_one.trans_le h
  refine ⟨Cσ*(C*B)*B*(∑' n : ℕ, a^n),ρ/2,by positivity,half_pos hρ,?_⟩
  intro t ht x y
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have F (n : ℕ) : MemLp (I n t ht x y) (ENNReal.ofReal q') P :=
    ChaosNelson.memLp_integral D basis q' hq2 n (K n t ht x y)
  have hLow (n : ℕ) : MemLp (I n t ht x y) (ENNReal.ofReal q) P :=
    (F n).mono_exponent hqq
  have hpos : 0 ≤ Z t x y := by positivity
  have he (n : ℕ) : ‖I n t ht x y‖^2 ≤
      (Z t x y)^2*(Q ρ)^n*Real.exp (ρ*t) :=
    norm_sq_le μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ρ hρ n t ht x y
  have hbound (n : ℕ) : lpNorm (I n t ht x y) (ENNReal.ofReal q) P ≤
      Z t x y*Real.exp (ρ*t/2)*a^n := by
    have hh := GeometricChaosLp.norm_lift_le D basis (fun n ↦ K n t ht x y)
      (Z t x y) (Q ρ) (ρ*t) hpos hQ he q' hq2 n
    refine (ENNReal.toReal_mono (F n).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hqq)).trans ?_
    simpa only [Lp.norm_toLp,a,lpNorm,term] using hh
  have hmaj := hgeom.mul_left (Z t x y*Real.exp (ρ*t/2))
  have hs := Summable.of_nonneg_of_le (fun _ ↦ lpNorm_nonneg) hbound hmaj
  refine ⟨hLow,hs,(hs.tsum_le_tsum hbound hmaj).trans ?_⟩
  rw [tsum_mul_left]
  have hp := HeatProfileDilation.profile_bound p r dw wexp c C
    (one_div_pos.mpr (sub_pos.mpr hdw)) hc hC hl (c/2) (half_pos hc) t ht x y
  let L := Cσ*(C*B)*Real.exp (ρ*t/2)*(∑' n : ℕ, a^n)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  calc
    _ = L*(t^(-r)*Real.exp (-(c/2*(dist x y^dw/t)^wexp))) := by dsimp only [L]; ring
    _ ≤ L*(B*p (σ*t) x y) := mul_le_mul_of_nonneg_left hp hL
    _ = _ := by
      dsimp only [L]
      rw [show ρ*t/2 = ρ/2*t by ring]
      ac_rfl

end BCCK.FundamentalColoredSeries
