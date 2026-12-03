module

public import BCCK.SourceWhiteMildIncrements

/-! # A common constant for the actual white mild increments -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1800000

namespace BCCK.SourceWhiteUniformMildIncrements

universe u v

/-- The final white bound uses only numerical source parameters. -/
def coefficient (r dw q c C κ W β a b θt θx p N : ℝ) : ℝ :=
  let A := HeatInitialIncrementsUniform.coefficient r dw q c C a κ W θt N
  let M := WhiteChaosUniformWindow.cap r C β p N b.toNNReal
  let J := SourceWhiteStochasticIncrement.constant r dw q c C κ W (θx/κ) θt b.toNNReal p M
  (3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*J)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (k : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ k) (sdata : SourceHeatKernelProperties.SemigroupData μ k)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hdw : 0 < dw) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ k t x z)
  (hupper : ∀ t > 0, ∀ x z,
    k t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
  (κ W : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W)

local notation "diag" => (fun t ht x ↦
  SourceHeatAbsoluteTimeDifference.uniform_upper k r dw q c C hc hC hupper t ht x x)

include hr hdw hq hc hC hlower hupper sdata hκ hW hw in
/-- The white increment constant precedes the sample space, noise, basis
and initial profile. Only the original essential norm cap is used. -/
theorem source_moment_le (dh : ℝ) (hrDim : r = dh/dw) (β N : ℝ) (hN : 0 ≤ N)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (θt θx : ℝ)
    (ht : 0 < θt) (htmax : θt < HolderSourceExponents.time 0 dw dh)
    (hx : 0 < θx) (hxmax : θx < HolderSourceExponents.space 0 dw dh κ)
    (p : ℝ) (hp : 2 ≤ p) :
    0 < coefficient r dw q c C κ W β a b θt θx p N ∧ ∀ {Ω : Type u} [MeasurableSpace Ω]
      {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
      {ι : Type v} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
      (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ),
      lpNorm u₀ ∞ μ ≤ N →
      let U := WhiteChaosConvolution.coefficient μ k heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis
      ∀ s t : ℝ × X, s.1 ∈ Icc a b → t.1 ∈ Icc a b →
      Integrable (fun ω ↦ |U ((s.1,ω),s.2)-U ((t.1,ω),t.2)|^p) P ∧
      (∫ ω, |U ((s.1,ω),s.2)-U ((t.1,ω),t.2)|^p ∂P) ≤
        coefficient r dw q c C κ W β a b θt θx p N *
          (|s.1-t.1|^(θt*p)+dist s.2 t.2^(θx*p)) := by
  have htime : HolderSourceExponents.time 0 dw dh = (1-r)/2 := by
    unfold HolderSourceExponents.time
    rw [hrDim]
    field_simp [hdw.ne']
    ring
  have ht1 : θt < 1 := by rw [htime] at htmax; linarith
  obtain ⟨θ, hθ, hθ1, hxθ, hax⟩ :=
    HolderSourceExponents.spatial_interpolation 0 dw dh κ hdw θx hκ hx hxmax
  have hθ_explicit : θx/κ = θ := by
    apply (div_eq_iff hκ.ne').mpr
    simpa only [mul_comm] using hxθ.symm
  have hat := HolderSourceExponents.temporal_integrable 0 dw dh hdw θt htmax
  rw [← hrDim, mul_zero, zero_sub] at hax hat
  let A := HeatInitialIncrementsUniform.coefficient r dw q c C a κ W θt N
  have hA : 0 < A :=
    HeatInitialIncrementsUniform.coefficient_pos r dw q c C a κ W θt N hc hC ha hW.le hN ht1
  have hdet := HeatInitialIncrementsUniform.source_bound_fixed μ k heat r dw q c C
    hr hdw hq hc hC hlower hupper sdata a κ W θt (κ*θ) N ha
    (mul_pos hκ hθ) (mul_le_of_le_one_right hκ.le hθ1.le) ht ht1 hW.le hN hw
  let B : ℝ≥0 := ⟨b,(ha.trans_le hab).le⟩
  let M := WhiteChaosUniformWindow.cap r C β p N B
  let J := SourceWhiteStochasticIncrement.constant r dw q c C κ W θ θt B p M
  have hM : 0 ≤ M := WhiteChaosUniformWindow.cap_nonneg r C β p N B hN
  have hJ : 0 ≤ J := SourceWhiteStochasticIncrement.constant_nonneg r dw q c C hC κ W θ θt ht hax hat B p M hp hM
  let K := (3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*J)
  have hB : b.toNNReal = B := Subtype.ext (Real.coe_toNNReal b (ha.trans_le hab).le)
  have hK : coefficient r dw q c C κ W β a b θt θx p N = K := by
    simp [coefficient, hB, hθ_explicit, K, A, M, J]
  rw [hK]
  refine ⟨by positivity, ?_⟩
  intro Ω _ P _ D ι basis u₀ h₀ hb hNorm
  dsimp only
  have hdOrig : ∀ s t, a ≤ s → a ≤ t → ∀ x y,
      |HeatInitialProfile.value μ k u₀ t x-HeatInitialProfile.value μ k u₀ s y| ≤
        A*(|t-s|^θt+dist x y^(κ*θ)) :=
    fun s t hs ht x y ↦ hdet u₀ hb hNorm t s ht hs x y
  have hm := (SourceWhiteMildIncrements.moment_le_fixed μ k heat sdata r dw q c C hr hr1
    hq hc hC hlower hupper κ W hW hw β u₀ h₀ hb D basis a ha B θ θt
    hθ hθ1 ht ht1 hax hat p hp N hNorm A hA hdOrig).2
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
    let U := WhiteChaosConvolution.coefficient μ k heat.measurable heat.nonneg heat.mass
      heat.symmetric heat.chapman r C diag hr1 hC.le β u₀ h₀ hb D basis
    have hf : (fun ω ↦ |U ((s.1,ω),s.2)-U ((t.1,ω),t.2)|^p) =
        fun ω ↦ |U ((t.1,ω),t.2)-U ((s.1,ω),s.2)|^p := by
      funext ω
      rw [abs_sub_comm]
    change Integrable (fun ω ↦ |U ((s.1,ω),s.2)-U ((t.1,ω),t.2)|^p) P ∧
      (∫ ω, |U ((s.1,ω),s.2)-U ((t.1,ω),t.2)|^p ∂P) ≤
        K*(|s.1-t.1|^(θt*p)+dist s.2 t.2^(θx*p))
    rw [hf,abs_sub_comm s.1 t.1,abs_of_nonneg (sub_nonneg.mpr hst),dist_comm s.2 t.2]
    simpa only [es,et,hxθ,add_comm] using hh

end BCCK.SourceWhiteUniformMildIncrements
