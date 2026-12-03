module
public import BCCK.SourceWhiteStochasticIncrement
public import BCCK.WhiteChaosMomentRate
public import BCCK.WhiteMildWellposedness
public import BCCK.MildIncrementMoments
public import BCCK.HolderSourceExponents
public import BCCK.WhiteChaosUniformWindow
public import BCCK.HeatInitialIncrementsUniform

/-! # Full source increments for the actual white mild solution on its original probability space -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
namespace BCCK.SourceWhiteMildIncrements

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (k : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ k) (sdata : SourceHeatKernelProperties.SemigroupData μ k)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hdw : 0 < dw) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ k t x z)
  (hupper : ∀ t > 0, ∀ x z,
    k t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
  (κ W : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W)
  (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "diag" => (fun t ht x ↦
  SourceHeatAbsoluteTimeDifference.uniform_upper k r dw q c C hc hC hupper t ht x x)
local notation "u" => WhiteChaosConvolution.coefficient μ k heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis
local notation "sol" => WhiteMildWellposedness.constructed μ k heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis
local notation "Φ" => fun (t : ℝ) (x : X) ↦
  RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel k t x) u

/-- The source stochastic term is the actual selected finite white process at its own terminal. -/
def terminal (T : ℝ≥0) (x : X) : WhiteScalarTerms.Term μ D where
  horizon := T
  field := (Φ) T x
  membership := WhiteChaosMildSolution.local_membership μ k heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis T x
  measurable_field := WhiteChaosConvolution.measurable_scalar μ k heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis T x
  adapted_field := WhiteChaosConvolution.adapted_scalar μ k heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis T x

include sdata hr hq hlower hW hw in
/-- The actual original white increment with its explicit uniform moment and deterministic witnesses. -/
theorem moment_le_fixed (T₀ : ℝ) (hT₀ : 0 < T₀) (T : ℝ≥0) (θx θt : ℝ)
    (hx : 0 < θx) (hx1 : θx < 1) (ht : 0 < θt) (ht1 : θt < 1)
    (hax : -1 < -r-2*κ*θx/dw) (hat : -1 < -r-2*θt) (p : ℝ) (hp : 2 ≤ p)
    (N : ℝ) (hN : lpNorm u₀ ∞ μ ≤ N) (A : ℝ) (hA : 0 < A)
    (hdet : ∀ s t, T₀ ≤ s → T₀ ≤ t → ∀ x y,
      |HeatInitialProfile.value μ k u₀ t x-HeatInitialProfile.value μ k u₀ s y| ≤
        A*(|t-s|^θt+dist x y^(κ*θx))) :
    let M := WhiteChaosUniformWindow.cap r C β p N T
    let K := SourceWhiteStochasticIncrement.constant r dw q c C κ W θx θt T p M
    let L := (3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*K)
    0 ≤ L ∧ ∀ s t : ℝ≥0, T₀ ≤ (s:ℝ) → s ≤ t → t ≤ T → ∀ x y : X,
      Integrable (fun ω ↦ |u (((t:ℝ),ω),x)-u (((s:ℝ),ω),y)| ^ p) P ∧
      (∫ ω, |u (((t:ℝ),ω),x)-u (((s:ℝ),ω),y)| ^ p ∂P) ≤
        L*(dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let M := WhiteChaosUniformWindow.cap r C β p N T
  have hM : 0 ≤ M := WhiteChaosUniformWindow.cap_nonneg r C β p N T (lpNorm_nonneg.trans hN)
  have hmom (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) (y : X) :
      Integrable (fun ω ↦ |u ((s,ω),y)|^p) P ∧
        (∫ ω, |u ((s,ω),y)|^p ∂P) ≤ M := by
    let S : ℝ≥0 := ⟨s,hs.1.le⟩
    exact WhiteChaosUniformWindow.finite_window μ k heat r C diag hr1 hC.le
      β D basis u₀ h₀ hb sol p N hp hN T S hs.1 (NNReal.coe_le_coe.mp hs.2) y
  have hi s hs y := (hmom s hs y).1
  have hm s hs y := (hmom s hs y).2
  have ha : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ u ((s,ω),y)) P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Eventually.of_forall (fun y ↦
      (WhiteChaosAdapted.field_measurable_at μ k heat.measurable heat.nonneg heat.mass heat.symmetric
        heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis s hs.1 y).aestronglyMeasurable)
  have hu := WhiteChaosConvolution.measurable_U μ k heat.measurable heat.nonneg heat.mass heat.symmetric
    heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis
  let K := SourceWhiteStochasticIncrement.constant r dw q c C κ W θx θt T p M
  obtain ⟨hK,hsto⟩ := SourceWhiteStochasticIncrement.moment_le_fixed μ k heat r dw q c C
    hr hq hc hC hlower hupper sdata κ W θx θt hW hw hx hx1 ht ht1 hax hat
    D basis T u hu p M hp hM hi hm ha
  change 0 ≤ (3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*K) ∧ _
  refine ⟨by positivity,?_⟩
  intro s t hs hst htT x y
  have hst' : (s:ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have h₁ := WhiteChaosMildSolution.mild_ae μ k heat.measurable heat.nonneg heat.mass heat.symmetric
    heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis t x
  have h₂ := WhiteChaosMildSolution.mild_ae μ k heat.measurable heat.nonneg heat.mass heat.symmetric
    heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis s y
  let l := terminal μ k heat r dw q c C hr1 hc hC hupper β u₀ h₀ hb D basis t x
  let e := terminal μ k heat r dw q c C hr1 hc hC hupper β u₀ h₀ hb D basis s y
  let v := fun ω ↦ WhiteScalarTerms.value basis l ω - WhiteScalarTerms.value basis e ω
  let m := HeatInitialProfile.value μ k u₀ t x - HeatInitialProfile.value μ k u₀ s y
  have hlval : WhiteScalarTerms.value basis l =
      WhiteChaosMildSolution.process μ k heat.measurable heat.nonneg heat.mass heat.symmetric
        heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis t x t := rfl
  have heval : WhiteScalarTerms.value basis e =
      WhiteChaosMildSolution.process μ k heat.measurable heat.nonneg heat.mass heat.symmetric
        heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis s y s := rfl
  have he : ∀ᵐ ω ∂P, u (((t:ℝ),ω),x)-u (((s:ℝ),ω),y) = m+β*v ω := by
    filter_upwards [h₁,h₂] with ω h₁ h₂
    dsimp only [m,v]
    rw [h₁,h₂,← congrFun hlval ω,← congrFun heval ω]
    ring
  have hv := hsto s t (NNReal.coe_pos.mp (hT₀.trans_le hs)) hst htT x y l e rfl rfl le_rfl le_rfl
  have hd : |m| ≤ A * (dist x y^(κ*θx)+((t:ℝ)-(s:ℝ))^θt) := by
    simpa only [m,abs_of_nonneg (sub_nonneg.mpr hst'),add_comm] using hdet s t hs (hs.trans hst') x y
  have hu' : AEMeasurable (fun ω ↦ u (((t:ℝ),ω),x)-u (((s:ℝ),ω),y)) P :=
    ((hu.comp (by fun_prop)).sub (hu.comp (by fun_prop))).aemeasurable
  have hpow := MildIncrementMoments.combine P p hp hu' β m (dist x y^(κ*θx)) (((t:ℝ)-(s:ℝ))^θt)
    A K (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hst') _) hA.le he hd hv.1
    (by simpa only [← Real.rpow_mul dist_nonneg,← Real.rpow_mul (sub_nonneg.mpr hst')] using hv.2)
  simpa only [← Real.rpow_mul dist_nonneg,← Real.rpow_mul (sub_nonneg.mpr hst')] using hpow

include sdata hr hdw hq hlower hκ hW hw in
/-- Every real moment of order at least two of the literal white solution has the strict source powers. -/
theorem moment_le (T₀ : ℝ) (hT₀ : 0 < T₀) (T : ℝ≥0) (θx θt : ℝ)
    (hx : 0 < θx) (hx1 : θx < 1) (ht : 0 < θt) (ht1 : θt < 1)
    (hax : -1 < -r-2*κ*θx/dw) (hat : -1 < -r-2*θt) (p : ℝ) (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ≥0, T₀ ≤ (s:ℝ) → s ≤ t → t ≤ T → ∀ x y : X,
      Integrable (fun ω ↦ |u (((t:ℝ),ω),x)-u (((s:ℝ),ω),y)| ^ p) P ∧
      (∫ ω, |u (((t:ℝ),ω),x)-u (((s:ℝ),ω),y)| ^ p ∂P) ≤
        K*(dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  obtain ⟨A,hA,hdet⟩ := HeatInitialIncrements.source_bound μ k heat u₀ hb
    r dw q c C hr hdw hq hc hC hlower hupper sdata T₀ κ W θt (κ*θx)
    hT₀ (mul_pos hκ hx) (mul_le_of_le_one_right hκ.le hx1.le) ht ht1 hW.le hw
  let M := WhiteChaosUniformWindow.cap r C β p (lpNorm u₀ ∞ μ) T
  let K := SourceWhiteStochasticIncrement.constant r dw q c C κ W θx θt T p M
  let L := (3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*K)
  have h := moment_le_fixed μ k heat sdata r dw q c C hr hr1 hq hc hC hlower hupper
    κ W hW hw β u₀ h₀ hb D basis T₀ hT₀ T θx θt hx hx1 ht ht1 hax hat p hp
    (lpNorm u₀ ∞ μ) le_rfl A hA hdet
  exact ⟨L,h.1,h.2⟩

include sdata hr hdw hq hlower hκ hW hw in
/-- On every positive source interval, the actual white solution has the exact dimensional exponents. -/
theorem source_moment_le (dh : ℝ) (hrDim : r = dh/dw)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (θt θx : ℝ)
    (ht : 0 < θt) (htmax : θt < HolderSourceExponents.time 0 dw dh)
    (hx : 0 < θx) (hxmax : θx < HolderSourceExponents.space 0 dw dh κ)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ × X, s.1 ∈ Icc a b → t.1 ∈ Icc a b →
      Integrable (fun ω ↦ |u ((s.1,ω),s.2)-u ((t.1,ω),t.2)| ^ p) P ∧
      (∫ ω, |u ((s.1,ω),s.2)-u ((t.1,ω),t.2)| ^ p ∂P) ≤
        K*(|s.1-t.1| ^ (θt*p)+dist s.2 t.2^(θx*p)) := by
  have ht1 : θt < 1 := by
    have htmax' : HolderSourceExponents.time 0 dw dh ≤ 1 := by
      have he : HolderSourceExponents.time 0 dw dh = (1-dh/dw)/2 := by
        unfold HolderSourceExponents.time
        field_simp [hdw.ne']
        ring
      rw [he]
      linarith
    exact htmax.trans_le htmax'
  obtain ⟨θ,hθ,hθ1,hxθ,hx'⟩ :=
    HolderSourceExponents.spatial_interpolation 0 dw dh κ hdw θx hκ hx hxmax
  have htx := HolderSourceExponents.temporal_integrable 0 dw dh hdw θt htmax
  rw [← hrDim,mul_zero,zero_sub] at hx' htx
  let B : ℝ≥0 := ⟨b,(ha.trans_le hab).le⟩
  obtain ⟨K,hK,hm⟩ := moment_le μ k heat sdata r dw q c C hr hr1 hdw hq hc hC hlower hupper
    κ W hκ hW hw β u₀ h₀ hb D basis a ha B θ θt hθ hθ1 ht ht1 hx' htx p hp
  refine ⟨K,hK,?_⟩
  intro s t hs hts
  let sn : ℝ≥0 := ⟨s.1,(ha.trans_le hs.1).le⟩
  let tn : ℝ≥0 := ⟨t.1,(ha.trans_le hts.1).le⟩
  have es : (sn:ℝ) = s.1 := rfl
  have et : (tn:ℝ) = t.1 := rfl
  rcases le_total t.1 s.1 with hst | hst
  · have hh := hm tn sn hts.1 (NNReal.coe_le_coe.mp hst) (NNReal.coe_le_coe.mp hs.2) s.2 t.2
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    simpa only [es,et,hxθ,add_comm] using hh
  · have hh := hm sn tn hs.1 (NNReal.coe_le_coe.mp hst) (NNReal.coe_le_coe.mp hts.2) t.2 s.2
    have hf : (fun ω ↦ |u ((s.1,ω),s.2)-u ((t.1,ω),t.2)| ^ p) =
        fun ω ↦ |u ((t.1,ω),t.2)-u ((s.1,ω),s.2)| ^ p := by
      funext ω
      rw [abs_sub_comm]
    rw [hf,abs_sub_comm s.1 t.1,abs_of_nonneg (sub_nonneg.mpr hst),dist_comm s.2 t.2]
    simpa only [es,et,hxθ,add_comm] using hh

end BCCK.SourceWhiteMildIncrements
