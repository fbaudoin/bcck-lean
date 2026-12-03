module
public import BCCK.ColoredChaosUniformConvolutionIncrement
public import BCCK.ColoredChaosMildSolution
public import BCCK.MildIncrementMoments
public import BCCK.HolderSourceExponents
public import BCCK.HeatInitialIncrementsUniform

/-! # Uniform moment increments for the original canonical colored solution -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace BCCK.SourceColoredUniformMildIncrements

/-- The colored mild increment coefficient for an interpolation factor. -/
def windowCoefficient (γ r dw q c C κ W β T₀ θx θt p N : ℝ) (T : ℝ≥0) : ℝ :=
  let A := HeatInitialIncrementsUniform.coefficient r dw q c C T₀ κ W θt N
  let K := ColoredChaosUniformConvolutionIncrement.coefficient γ r dw q c C κ W β θx θt T p N
  (3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*K)

/-- This coefficient depends only on the numerical data in the source. -/
def coefficient (γ r dw q c C κ W β a b θt θx p N : ℝ) : ℝ :=
  windowCoefficient γ r dw q c C κ W β a (θx/κ) θt p N b.toNNReal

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
  (β : ℝ)

local notation "Sob" => RieszSobolev.Sobolev μ γ k heat.measurable
local notation "ub" => SourceHeatAbsoluteTimeDifference.uniform_upper k r dw q c C hc hC hupper
local notation "U[" f ", " hf ", " hb ", " D ", " basis "]" =>
  ColoredChaosConvolution.coefficient μ k heat r C ub γ hγ hγr hC.le hD f hf hb β D basis
local notation "Sto[" f ", " hf ", " hb ", " D ", " basis "]" =>
  ColoredChaosConvolutionIncrements.value μ k heat r dw q c C hc hC hupper γ hγ hγr hD f hf hb β D basis

include sdata hr hdw hq hlower hκ hW hw in
/-- The actual mild increment has one bound for all supplied original noises and bounded profiles under the same essential-norm cap. -/
theorem moment_le (T₀ : ℝ) (hT₀ : 0 < T₀) (T : NNReal) (θx θt : ℝ)
    (hx : 0 < θx) (hx1 : θx < 1) (ht : 0 < θt) (ht1 : θt < 1)
    (hax : -1 < 2*γ-r-2*κ*θx/dw) (hat : -1 < 2*γ-r-2*θt)
    (p : ℝ) (hp : 2 ≤ p) (N : ℝ) (hN : 0 ≤ N) :
    0 < windowCoefficient γ r dw q c C κ W β T₀ θx θt p N T ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete],
      ∀ (D : IsonormalData.Data Sob Ω P)
        {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space Sob)),
      ∀ (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ), lpNorm u₀ ∞ μ ≤ N →
      ∀ s t : NNReal, T₀ ≤ (s:ℝ) → s ≤ t → t ≤ T → ∀ x y : X,
      Integrable (fun ω ↦ |U[u₀,h₀,hb,D,basis] (((t:ℝ),ω),x)-U[u₀,h₀,hb,D,basis] (((s:ℝ),ω),y)| ^ p) P ∧
      (∫ ω, |U[u₀,h₀,hb,D,basis] (((t:ℝ),ω),x)-U[u₀,h₀,hb,D,basis] (((s:ℝ),ω),y)| ^ p ∂P) ≤
        windowCoefficient γ r dw q c C κ W β T₀ θx θt p N T *
          (dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  let K := ColoredChaosUniformConvolutionIncrement.coefficient γ r dw q c C κ W β θx θt T p N
  obtain ⟨hK,hsto⟩ := ColoredChaosUniformConvolutionIncrement.moment_le
    μ k heat sdata r dw q c C hr hq hc hC hlower hupper γ hγ hγr hD κ W hW hw β
    T θx θt hx hx1 ht ht1 hax hat p hp N hN
  let A := HeatInitialIncrementsUniform.coefficient r dw q c C T₀ κ W θt N
  have hA : 0 < A := HeatInitialIncrementsUniform.coefficient_pos r dw q c C T₀ κ W θt N
    hc hC hT₀ hW.le hN ht1
  have hdet := HeatInitialIncrementsUniform.source_bound_fixed μ k heat
    r dw q c C hr hdw hq hc hC hlower hupper sdata T₀ κ W θt (κ*θx) N
    hT₀ (mul_pos hκ hx) (mul_le_of_le_one_right hκ.le hx1.le) ht ht1 hW.le hN hw
  have he : windowCoefficient γ r dw q c C κ W β T₀ θx θt p N T =
      (3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*K) := rfl
  rw [he]
  refine ⟨by positivity,?_⟩
  intro Ω mΩ P hComplete D ι basis u₀ h₀ hb hNorm s t hs hst htT x y
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hst' : (s:ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have hs' : 0 < (s:ℝ) := hT₀.trans_le hs
  have ht' : 0 < (t:ℝ) := hs'.trans_le hst'
  have h₁ := ColoredHeatMildIdentity.mild_ae μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis t ht' x
  have h₂ := ColoredHeatMildIdentity.mild_ae μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis s hs' y
  let v := fun ω ↦ Sto[u₀,h₀,hb,D,basis] t x ω-Sto[u₀,h₀,hb,D,basis] s y ω
  let m := HeatInitialProfile.value μ k u₀ t x-HeatInitialProfile.value μ k u₀ s y
  have he : ∀ᵐ ω ∂P, U[u₀,h₀,hb,D,basis] (((t:ℝ),ω),x)-U[u₀,h₀,hb,D,basis] (((s:ℝ),ω),y) = m+β*v ω := by
    filter_upwards [h₁,h₂] with ω h₁ h₂
    dsimp only [m,v,ColoredChaosConvolution.coefficient,
      ColoredChaosConvolutionIncrements.value]
    rw [h₁,h₂]
    ring
  have hv := hsto D basis u₀ h₀ hb hNorm s t (NNReal.coe_pos.mp hs') hst htT x y
  have hd : |m| ≤ A*(dist x y^(κ*θx)+((t:ℝ)-(s:ℝ))^θt) := by
    simpa only [m,abs_of_nonneg (sub_nonneg.mpr hst'),add_comm] using
      hdet u₀ hb hNorm t s (hs.trans hst') hs x y
  have hu := ColoredChaosConvolution.measurable_coefficient
    μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis
  have hu' : AEMeasurable (fun ω ↦ U[u₀,h₀,hb,D,basis] (((t:ℝ),ω),x)-U[u₀,h₀,hb,D,basis] (((s:ℝ),ω),y)) P :=
    ((hu.comp (by fun_prop)).sub (hu.comp (by fun_prop))).aemeasurable
  have hpow := MildIncrementMoments.combine P p hp hu' β m
    (dist x y^(κ*θx)) (((t:ℝ)-(s:ℝ))^θt) A K
    (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hst') _)
    hA.le he hd hv.1
    (by simpa only [← Real.rpow_mul dist_nonneg,← Real.rpow_mul (sub_nonneg.mpr hst')]
      using hv.2)
  simpa only [← Real.rpow_mul dist_nonneg,← Real.rpow_mul (sub_nonneg.mpr hst')] using hpow
include sdata hr hdw hq hlower hκ hW hw in
/-- The paper’s strict dimensional increment orders hold with one constant for the permitted scalar data. -/
theorem source_moment_le (dh : ℝ) (hrDim : r = dh/dw)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (θt θx : ℝ)
    (ht : 0 < θt) (htmax : θt < HolderSourceExponents.time γ dw dh)
    (hx : 0 < θx) (hxmax : θx < HolderSourceExponents.space γ dw dh κ)
    (p : ℝ) (hp : 2 ≤ p) (N : ℝ) (hN : 0 ≤ N) :
    0 < coefficient γ r dw q c C κ W β a b θt θx p N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete],
      ∀ (D : IsonormalData.Data Sob Ω P)
        {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space Sob)),
      ∀ (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ), lpNorm u₀ ∞ μ ≤ N →
      ∀ s t : ℝ × X, s.1 ∈ Icc a b → t.1 ∈ Icc a b →
      Integrable (fun ω ↦ |U[u₀,h₀,hb,D,basis] ((s.1,ω),s.2)-U[u₀,h₀,hb,D,basis] ((t.1,ω),t.2)| ^ p) P ∧
      (∫ ω, |U[u₀,h₀,hb,D,basis] ((s.1,ω),s.2)-U[u₀,h₀,hb,D,basis] ((t.1,ω),t.2)| ^ p ∂P) ≤
        coefficient γ r dw q c C κ W β a b θt θx p N *
          (|s.1-t.1| ^ (θt*p)+dist s.2 t.2^(θx*p)) := by
  have hα : -1 < 2*γ-dh/dw := by rw [← hrDim]; linarith
  have hα' : 2*γ < dh/dw := by rwa [← hrDim]
  have ht1 : θt < 1 := htmax.trans
    (HolderSourceExponents.time_range γ dw dh hdw hα hα').2
  obtain ⟨θ,hθ,hθ1,hxθ,hx'⟩ :=
    HolderSourceExponents.spatial_interpolation γ dw dh κ hdw θx hκ hx hxmax
  have hθ_explicit : θx/κ = θ := by
    apply (div_eq_iff hκ.ne').mpr
    simpa only [mul_comm] using hxθ.symm
  have htx := HolderSourceExponents.temporal_integrable γ dw dh hdw θt htmax
  rw [← hrDim] at hx' htx
  let B : NNReal := ⟨b,(ha.trans_le hab).le⟩
  obtain ⟨hK,hm⟩ := moment_le μ k heat sdata r dw q c C hr hdw hq hc hC hlower hupper
    γ hγ hγr hD κ W hκ hW hw β a ha B θ θt
    hθ hθ1 ht ht1 hx' htx p hp N hN
  have hB : b.toNNReal = B := Subtype.ext (Real.coe_toNNReal b (ha.trans_le hab).le)
  rw [coefficient, hθ_explicit, hB]
  refine ⟨hK,?_⟩
  intro Ω mΩ P hComplete D ι basis u₀ h₀ hb hNorm s t hs hts
  let sn : NNReal := ⟨s.1,(ha.trans_le hs.1).le⟩
  let tn : NNReal := ⟨t.1,(ha.trans_le hts.1).le⟩
  have es : (sn:ℝ) = s.1 := rfl
  have et : (tn:ℝ) = t.1 := rfl
  rcases le_total t.1 s.1 with hst | hst
  · have hh := hm D basis u₀ h₀ hb hNorm tn sn hts.1 (NNReal.coe_le_coe.mp hst) (NNReal.coe_le_coe.mp hs.2) s.2 t.2
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    simpa only [es,et,hxθ,add_comm] using hh
  · have hh := hm D basis u₀ h₀ hb hNorm sn tn hs.1 (NNReal.coe_le_coe.mp hst) (NNReal.coe_le_coe.mp hts.2) t.2 s.2
    have hf : (fun ω ↦ |U[u₀,h₀,hb,D,basis] ((s.1,ω),s.2)-U[u₀,h₀,hb,D,basis] ((t.1,ω),t.2)| ^ p) =
        fun ω ↦ |U[u₀,h₀,hb,D,basis] ((t.1,ω),t.2)-U[u₀,h₀,hb,D,basis] ((s.1,ω),s.2)| ^ p := by
      funext ω
      rw [abs_sub_comm]
    rw [hf,abs_sub_comm s.1 t.1,abs_of_nonneg (sub_nonneg.mpr hst),
      dist_comm s.2 t.2]
    simpa only [es,et,hxθ,add_comm] using hh
end BCCK.SourceColoredUniformMildIncrements
