module
public import BCCK.FundamentalColoredSeries
public import BCCK.LpSeriesTransport

/-! # The actual original colored endpoint sum and its moment bounds -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.FundamentalColoredSum
open FundamentalColoredWiener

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

local notation "I" => term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

/-- The actual endpoint random variable is the sum of its source Wiener chaoses. -/
def value (t : ℝ) (ht : 0 < t) (x y : X) : Lp ℝ 2 P := ∑' n, I n t ht x y
local notation "V" => value μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis

include hdw hl in
theorem hasSum_value (t : ℝ) (ht : 0 < t) (x y : X) :
    HasSum (fun n ↦ I n t ht x y) (V t ht x y) := by
  obtain ⟨_,_,_,_,h⟩ := FundamentalColoredSeries.summable_norm μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis 2 one_le_two
  have hs := (h t ht x y).2.1
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [ENNReal.ofReal_ofNat,Lp.norm_def,lpNorm] using hs

include hdw hl in
/-- The actual endpoint random variables have the heat majorant at every real order at least one. -/
theorem lpNorm_value (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ x y : X,
      MemLp (V t ht x y) (ENNReal.ofReal q) P ∧
      lpNorm (V t ht x y) (ENNReal.ofReal q) P ≤ A*Real.exp (E*t)*p (σ*t) x y := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let q' := max q 2
  have hq' : 2 ≤ q' := le_max_right _ _
  have hα : (2:ℝ≥0∞) ≤ ENNReal.ofReal q' := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq'
  have hqle : ENNReal.ofReal q ≤ ENNReal.ofReal q' :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  let : Fact (1 ≤ ENNReal.ofReal q') := ⟨(by norm_num : (1:ℝ≥0∞) ≤ 2).trans hα⟩
  obtain ⟨A,E,hA,hE,h⟩ := FundamentalColoredSeries.summable_norm μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis q' (hq.trans (le_max_left _ _))
  refine ⟨A,E,hA,hE,?_⟩
  intro t ht x y
  obtain ⟨hm,hs,hb⟩ := h t ht x y
  have hs' : Summable (fun n ↦ ‖(hm n).toLp (I n t ht x y)‖) := by
    simpa only [Lp.norm_toLp,lpNorm] using hs
  obtain ⟨hv,hvsum⟩ := LpSeriesTransport.memLp_hasSum_of_summable P _ hα
    (fun n ↦ I n t ht x y) (V t ht x y)
    (hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis t ht x y) hm hs'
  refine ⟨hv.mono_exponent hqle,?_⟩
  calc
    _ ≤ lpNorm (V t ht x y) (ENNReal.ofReal q') P :=
      ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hqle)
    _ = ‖(∑' n, (hm n).toLp (I n t ht x y))‖ := by
      rw [hvsum.tsum_eq,Lp.norm_toLp]
      rfl
    _ ≤ ∑' n, lpNorm (I n t ht x y) (ENNReal.ofReal q') P := by
      simpa only [Lp.norm_toLp,lpNorm] using norm_tsum_le_tsum_norm hs'
    _ ≤ _ := hb

end BCCK.FundamentalColoredSum
