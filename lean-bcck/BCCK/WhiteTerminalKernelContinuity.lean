module
public import BCCK.HeatWindowRows
public import BCCK.WhiteHeatConvolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Genuine terminal white-kernel continuity via original time translations

Finite-window original L² heat rows are reflected and translated by the actual
Lebesgue-preserving map u=T−s, then restricted to original positive time. No
moving-terminal integrable envelope or supplied terminal continuity is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.WhiteTerminalKernelContinuity

/-- Literal real-time reflection and translation, before any positive-time restriction. -/
def reflection (T : ℝ) : C(ℝ, ℝ) := ⟨fun s ↦ T - s, continuous_const.sub continuous_id⟩

/-- The original time coordinate change preserves the actual full Lebesgue measure. -/
theorem measurePreserving_reflection (T : ℝ) :
    MeasurePreserving (reflection T) (volume : Measure ℝ) volume :=
  volume.measurePreserving_sub_left T

/-- Reflection and translation vary continuously as actual continuous real-time maps. -/
theorem continuous_reflection : Continuous reflection :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous (fun q : ℝ × ℝ ↦ q.1 - q.2) by fun_prop)

/-- Continuous restriction from full original Lebesgue time to original positive time. -/
def restriction {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Lp H 2 (volume : Measure ℝ) →L[ℝ] TemporalNoise.Space H :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (by simpa only [one_smul, TemporalNoise.timeMeasure] using
      Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Ioi 0))

/-- Restriction retains the original representative under the genuine positive-time measure. -/
theorem restriction_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Lp H 2 (volume : Measure ℝ)) : restriction f =ᵐ[TemporalNoise.timeMeasure] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (r C : ℝ) (hr : r < 1) (hC : 0 ≤ C)
  (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (S : ℝ) (hS : 0 < S)

/-- Actual local terminal class, obtained by genuine translation of finite-window heat rows. -/
def window (T : ℝ) (x : X) : TemporalNoise.Space (Lp ℝ 2 μ) :=
  restriction (Lp.compMeasurePreserving (reflection T) (measurePreserving_reflection T)
    (HeatWindowRows.field μ p hp hsym hCK hcont r C hr hC hu S hS x))

/-- The local actual original class is jointly continuous in terminal time and space. -/
theorem continuous_window :
    Continuous (fun q : ℝ × X ↦ window μ p hp hsym hCK hcont r C hr hC hu S hS q.1 q.2) := by
  apply restriction.continuous.comp
  exact ((HeatWindowRows.continuous_field μ p hp hsym hCK hcont r C hr hC hu S hS).comp
    continuous_snd).compMeasurePreservingLp (continuous_reflection.comp continuous_fst)
      (fun q ↦ measurePreserving_reflection q.1) (by norm_num)

omit [FirstCountableTopology X] in
/-- The translated/restricted actual class recovers the literal original window rows a.e. -/
theorem window_ae (T : ℝ) (x : X) :
    window μ p hp hsym hCK hcont r C hr hC hu S hS T x =ᵐ[TemporalNoise.timeMeasure]
      (fun s ↦ HeatWindowRows.raw μ p hp hsym hCK S x (T - s)) := by
  let f := HeatWindowRows.field μ p hp hsym hCK hcont r C hr hC hu S hS x
  have he : Lp.compMeasurePreserving (reflection T) (measurePreserving_reflection T) f
      =ᵐ[volume] (fun s ↦ HeatWindowRows.raw μ p hp hsym hCK S x (T - s)) :=
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_reflection T)).trans
      ((measurePreserving_reflection T).quasiMeasurePreserving.ae_eq_comp
        (HeatWindowRows.field_ae μ p hp hsym hCK hcont r C hr hC hu S hS x))
  exact (restriction_ae _).trans (he.filter_mono (ae_mono Measure.restrict_le_self))

omit [FirstCountableTopology X] in
/-- Below the window horizon the translated class is exactly the actual original white kernel. -/
theorem window_eq_temporal [SigmaFinite μ] (T : ℝ) (hT : 0 < T) (hTS : T ≤ S) (x : X) :
    window μ p hp hsym hCK hcont r C hr hC hu S hS T x =
      WhiteHeatConvolution.temporal μ p hp hsym hCK r C hu hr hC T hT x := by
  apply Lp.ext
  filter_upwards [window_ae μ p hp hsym hCK hcont r C hr hC hu S hS T x,
    WhiteHeatConvolution.temporal_sections μ p hp hsym hCK r C hu hr hC T hT x,
    ae_restrict_mem measurableSet_Ioi] with s hw ht hspos
  rw [hw]
  by_cases hs : s ∈ Ioo (0 : ℝ) T
  · have hwin : T - s ∈ Ioo (0 : ℝ) S := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    simp only [HeatWindowRows.raw, dite_eq_left hwin]
    apply Lp.ext
    exact (HeatRows.row_ae μ p hp hsym hCK (T - s) hwin.1 x).trans (by
      simpa only [AdditiveHeatConvolution.kernel, ite_eq_left hs] using ht)
  · have hwin : T - s ∉ Ioo (0 : ℝ) S :=
      fun h ↦ hs ⟨hspos, sub_pos.mp h.1⟩
    simp only [HeatWindowRows.raw, dite_eq_right hwin]
    apply Lp.ext
    exact (Lp.coeFn_zero ℝ 2 μ).trans (by
      change (fun _ : X ↦ (0 : ℝ)) =ᵐ[μ] _
      simpa only [AdditiveHeatConvolution.kernel, ite_eq_right hs] using ht)

/-- Original white terminal kernel, with zero class at nonpositive terminal times. -/
def terminal [SigmaFinite μ] (T : ℝ) (x : X) : TemporalNoise.Space (Lp ℝ 2 μ) :=
  if hT : 0 < T then WhiteHeatConvolution.temporal μ p hp hsym hCK r C hu hr hC T hT x else 0

omit [FirstCountableTopology X] in
/-- One fixed integrable window realizes the actual terminal kernel at every smaller time. -/
theorem window_eq_terminal [SigmaFinite μ] (T : ℝ) (hTS : T ≤ S) (x : X) :
    window μ p hp hsym hCK hcont r C hr hC hu S hS T x =
      terminal μ p hp hsym hCK r C hr hC hu T x := by
  by_cases hT : 0 < T
  · simp only [terminal, dite_eq_left hT]
    exact window_eq_temporal μ p hp hsym hCK hcont r C hr hC hu S hS T hT hTS x
  · simp only [terminal, dite_eq_right hT]
    apply Lp.ext
    filter_upwards [window_ae μ p hp hsym hCK hcont r C hr hC hu S hS T x,
      ae_restrict_mem measurableSet_Ioi,
      Lp.coeFn_zero (Lp ℝ 2 μ) 2 TemporalNoise.timeMeasure] with s hw hs hz
    rw [hw, hz]
    have hwin : T - s ∉ Ioo (0 : ℝ) S := by
      intro h
      exact hT (lt_trans hs (sub_pos.mp h.1))
    simp only [HeatWindowRows.raw, dite_eq_right hwin, Pi.zero_apply]

include hcont in
/-- Genuine original terminal white kernels are jointly L² continuous, including time zero. -/
theorem continuous_terminal [SigmaFinite μ] :
    Continuous (fun q : ℝ × X ↦ terminal μ p hp hsym hCK r C hr hC hu q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  let S := max q₀.1 0 + 1
  have hS : 0 < S := by dsimp only [S]; linarith [le_max_right q₀.1 0]
  have hqS : q₀.1 < S := by dsimp only [S]; linarith [le_max_left q₀.1 0]
  apply (continuous_window μ p hp hsym hCK hcont r C hr hC hu S hS).continuousAt.congr
  filter_upwards [(continuous_fst.tendsto q₀).eventually (eventually_lt_nhds hqS)] with q hq
  exact window_eq_terminal μ p hp hsym hCK hcont r C hr hC hu S hS q.1 hq.le q.2

end BCCK.WhiteTerminalKernelContinuity
