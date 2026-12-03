module
public import BCCK.ColoredChaosConvolutionIncrements
public import BCCK.ColoredChaosMildSolution
public import BCCK.MildIncrementMoments
public import BCCK.HolderSourceExponents
/-! # Exact positive-order source moment increments on the original probability space

The stochastic bound is derived from the constructed colored coefficient. The deterministic
term uses the original semigroup. The final exponents are those of `thm:Holder`, lines 951–960;
no moment envelope is imposed on the mild-solution class.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.SourceColoredMildIncrements
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (k : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ k)
  (sdata : SourceHeatKernelProperties.SemigroupData μ k)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hdw : 0 < dw) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c*t^(-r)*Real.exp (-(C*(dist x z^dw/t)^q)) ≤ k t x z)
  (hupper : ∀ t > 0, ∀ x z,
    k t x z ≤ C*t^(-r)*Real.exp (-(c*(dist x z^dw/t)^q)))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (κ W : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ k heat.measurable) Ω P)
  {ι : Type*}
  (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ k heat.measurable)))

local notation "ub" => SourceHeatAbsoluteTimeDifference.uniform_upper k r dw q c C hc hC hupper
local notation "U" => ColoredChaosConvolution.coefficient μ k heat r C ub γ hγ hγr hC.le hD
  u₀ h₀ hb β D basis

local notation "Sto" => ColoredChaosConvolutionIncrements.value μ k heat r dw q c C hc hC
  hupper γ hγ hγr hD u₀ h₀ hb β D basis

include sdata hr hdw hq hlower hκ hW hw in
/-- Combine the actual stochastic and deterministic increments away from time zero. -/
theorem moment_le (T₀ : ℝ) (hT₀ : 0 < T₀) (T : NNReal) (θx θt : ℝ)
    (hx : 0 < θx) (hx1 : θx < 1) (ht : 0 < θt) (ht1 : θt < 1)
    (hax : -1 < 2*γ-r-2*κ*θx/dw) (hat : -1 < 2*γ-r-2*θt)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : NNReal, T₀ ≤ (s:ℝ) → s ≤ t → t ≤ T → ∀ x y : X,
      Integrable (fun ω ↦ |U (((t:ℝ),ω),x)-U (((s:ℝ),ω),y)| ^ p) P ∧
      (∫ ω, |U (((t:ℝ),ω),x)-U (((s:ℝ),ω),y)| ^ p ∂P) ≤
        K*(dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨K,hK,hsto⟩ := ColoredChaosConvolutionIncrements.moment_le
    μ k heat sdata r dw q c C hr hq hc hC hlower hupper γ hγ hγr hD
    κ W hW hw u₀ h₀ hb β D basis T θx θt hx hx1 ht ht1 hax hat p hp
  obtain ⟨A,hA,hdet⟩ := HeatInitialIncrements.source_bound μ k heat u₀ hb
    r dw q c C hr hdw hq hc hC hlower hupper sdata T₀ κ W θt (κ*θx)
    hT₀ (mul_pos hκ hx) (mul_le_of_le_one_right hκ.le hx1.le) ht ht1 hW.le hw
  refine ⟨(3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*K),by positivity,?_⟩
  intro s t hs hst htT x y
  have hst' : (s:ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have hs' : 0 < (s:ℝ) := hT₀.trans_le hs
  have ht' : 0 < (t:ℝ) := hs'.trans_le hst'
  have h₁ := ColoredHeatMildIdentity.mild_ae μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis t ht' x
  have h₂ := ColoredHeatMildIdentity.mild_ae μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis s hs' y
  let v := fun ω ↦ Sto t x ω-Sto s y ω
  let m := HeatInitialProfile.value μ k u₀ t x-HeatInitialProfile.value μ k u₀ s y
  have he : ∀ᵐ ω ∂P, U (((t:ℝ),ω),x)-U (((s:ℝ),ω),y) = m+β*v ω := by
    filter_upwards [h₁,h₂] with ω h₁ h₂
    dsimp only [m,v,ColoredChaosConvolution.coefficient,
      ColoredChaosConvolutionIncrements.value]
    rw [h₁,h₂]
    ring
  have hv := hsto s t (NNReal.coe_pos.mp hs') hst htT x y
  have hd : |m| ≤ A*(dist x y^(κ*θx)+((t:ℝ)-(s:ℝ))^θt) := by
    simpa only [m,abs_of_nonneg (sub_nonneg.mpr hst'),add_comm] using
      hdet s t hs (hs.trans hst') x y
  have hu := ColoredChaosConvolution.measurable_coefficient
    μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis
  have hu' : AEMeasurable (fun ω ↦ U (((t:ℝ),ω),x)-U (((s:ℝ),ω),y)) P :=
    ((hu.comp (by fun_prop)).sub (hu.comp (by fun_prop))).aemeasurable
  have hpow := MildIncrementMoments.combine P p hp hu' β m
    (dist x y^(κ*θx)) (((t:ℝ)-(s:ℝ))^θt) A K
    (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hst') _)
    hA.le he hd hv.1
    (by simpa only [← Real.rpow_mul dist_nonneg,← Real.rpow_mul (sub_nonneg.mpr hst')]
      using hv.2)
  simpa only [← Real.rpow_mul dist_nonneg,← Real.rpow_mul (sub_nonneg.mpr hst')] using hpow
include sdata hr hdw hq hlower hκ hW hw in
/-- All real moments with the paper's strict temporal and spatial exponent ranges. -/
theorem source_moment_le (dh : ℝ) (hrDim : r = dh/dw)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (θt θx : ℝ)
    (ht : 0 < θt) (htmax : θt < HolderSourceExponents.time γ dw dh)
    (hx : 0 < θx) (hxmax : θx < HolderSourceExponents.space γ dw dh κ)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ × X, s.1 ∈ Icc a b → t.1 ∈ Icc a b →
      Integrable (fun ω ↦ |U ((s.1,ω),s.2)-U ((t.1,ω),t.2)| ^ p) P ∧
      (∫ ω, |U ((s.1,ω),s.2)-U ((t.1,ω),t.2)| ^ p ∂P) ≤
        K*(|s.1-t.1| ^ (θt*p)+dist s.2 t.2^(θx*p)) := by
  have hα : -1 < 2*γ-dh/dw := by rw [← hrDim]; linarith
  have hα' : 2*γ < dh/dw := by rwa [← hrDim]
  have ht1 : θt < 1 := htmax.trans
    (HolderSourceExponents.time_range γ dw dh hdw hα hα').2
  obtain ⟨θ,hθ,hθ1,hxθ,hx'⟩ :=
    HolderSourceExponents.spatial_interpolation γ dw dh κ hdw θx hκ hx hxmax
  have htx := HolderSourceExponents.temporal_integrable γ dw dh hdw θt htmax
  rw [← hrDim] at hx' htx
  let B : NNReal := ⟨b,(ha.trans_le hab).le⟩
  obtain ⟨K,hK,hm⟩ := moment_le μ k heat sdata r dw q c C hr hdw hq hc hC hlower hupper
    γ hγ hγr hD κ W hκ hW hw u₀ h₀ hb β D basis a ha B θ θt
    hθ hθ1 ht ht1 hx' htx p hp
  refine ⟨K,hK,?_⟩
  intro s t hs hts
  let sn : NNReal := ⟨s.1,(ha.trans_le hs.1).le⟩
  let tn : NNReal := ⟨t.1,(ha.trans_le hts.1).le⟩
  have es : (sn:ℝ) = s.1 := rfl
  have et : (tn:ℝ) = t.1 := rfl
  rcases le_total t.1 s.1 with hst | hst
  · have hh := hm tn sn hts.1 (NNReal.coe_le_coe.mp hst) (NNReal.coe_le_coe.mp hs.2) s.2 t.2
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    simpa only [es,et,hxθ,add_comm] using hh
  · have hh := hm sn tn hs.1 (NNReal.coe_le_coe.mp hst) (NNReal.coe_le_coe.mp hts.2) t.2 s.2
    have hf : (fun ω ↦ |U ((s.1,ω),s.2)-U ((t.1,ω),t.2)| ^ p) =
        fun ω ↦ |U ((t.1,ω),t.2)-U ((s.1,ω),s.2)| ^ p := by
      funext ω
      rw [abs_sub_comm]
    rw [hf,abs_sub_comm s.1 t.1,abs_of_nonneg (sub_nonneg.mpr hst),
      dist_comm s.2 t.2]
    simpa only [es,et,hxθ,add_comm] using hh
end BCCK.SourceColoredMildIncrements
