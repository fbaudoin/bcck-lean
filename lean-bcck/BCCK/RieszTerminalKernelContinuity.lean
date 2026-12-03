module
public import BCCK.RieszWindowRows
public import BCCK.WhiteTerminalKernelContinuity
public import BCCK.AdditiveHeatConvolution

/-! # Actual colored terminal kernels via original time translation

Only the generic real-time reflection/restriction maps are reused from the white
unit. The window and terminal classes here use the genuine colored covariance
completion, and their equality follows from the actual full-row realization.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.RieszTerminalKernelContinuity
open WhiteTerminalKernelContinuity
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hD : 0 < 1 + 2 * γ - r)
local notation "H" => RieszSobolev.Sobolev μ γ p hp
local notation "W" => RieszWindowRows.raw μ p hp hn hmass hsym hCK r C hu γ hγ h2γr
local notation "F" =>
  RieszWindowRows.field μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD
local notation "G" => AdditiveHeatConvolution.temporal μ p hp hn hmass hsym hCK r C hu
  γ hγ h2γr hC hD

/-- Genuine translated original colored window, restricted to positive original time. -/
def window (S : ℝ) (hS : 0 < S) (T : ℝ) (x : X) : TemporalNoise.Space H :=
  restriction (Lp.compMeasurePreserving (reflection T) (measurePreserving_reflection T)
    (F S hS x))

/-- Actual colored translated windows are jointly continuous in terminal time and space. -/
theorem continuous_window (S : ℝ) (hS : 0 < S) :
    Continuous (fun q : ℝ × X ↦
      window μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS q.1 q.2) := by
  apply restriction.continuous.comp
  exact ((RieszWindowRows.continuous_field μ p hp hn hmass hsym hCK hcont r C hC hu
    γ hγ h2γr hD S hS).comp continuous_snd).compMeasurePreservingLp
      (continuous_reflection.comp continuous_fst) (fun q ↦ measurePreserving_reflection q.1)
        (by norm_num)

/-- The actual window representative is the literal translated original Sobolev heat row. -/
theorem window_ae (S : ℝ) (hS : 0 < S) (T : ℝ) (x : X) :
    window μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS T x
      =ᵐ[TemporalNoise.timeMeasure] (fun s ↦ W S x (T - s)) := by
  have he : Lp.compMeasurePreserving (reflection T) (measurePreserving_reflection T) (F S hS x)
      =ᵐ[volume] (fun s ↦ W S x (T - s)) :=
    (Lp.coeFn_compMeasurePreserving _ (measurePreserving_reflection T)).trans
      ((measurePreserving_reflection T).quasiMeasurePreserving.ae_eq_comp
        (RieszWindowRows.field_ae μ p hp hn hmass hsym hCK hcont r C hC hu
          γ hγ h2γr hD S hS x))
  exact (restriction_ae _).trans (he.filter_mono (ae_mono Measure.restrict_le_self))

/-- Genuine window/terminal equality uses actual full heat-row classes, including all null sets. -/
theorem window_eq_temporal (S : ℝ) (hS : 0 < S) (T : ℝ) (hT : 0 < T)
    (hTS : T ≤ S) (x : X) :
    window μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS T x = G T hT x := by
  apply Lp.ext
  filter_upwards [window_ae μ p hp hn hmass hsym hCK hcont r C hC hu
    γ hγ h2γr hD S hS T x,
    AdditiveHeatConvolution.temporal_ae μ p hp hn hmass hsym hCK r C hu
      γ hγ h2γr hC hD T hT x, ae_restrict_mem measurableSet_Ioi] with s hw ht hspos
  rw [hw, ht]
  by_cases hs : 0 < s ∧ s < T
  · have hwin : T - s ∈ Ioo (0 : ℝ) S := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    simp only [RieszWindowRows.raw, dite_eq_left hwin, dite_eq_left hs]
  · have hwin : T - s ∉ Ioo (0 : ℝ) S := fun h ↦ hs ⟨hspos, sub_pos.mp h.1⟩
    simp only [RieszWindowRows.raw, dite_eq_right hwin, dite_eq_right hs]

/-- Actual colored terminal class, with literal zero at every nonpositive terminal time. -/
def terminal (T : ℝ) (x : X) : TemporalNoise.Space H := if hT : 0 < T then G T hT x else 0

/-- A single genuine window realizes every smaller terminal class, including zero. -/
theorem window_eq_terminal (S : ℝ) (hS : 0 < S) (T : ℝ) (hTS : T ≤ S) (x : X) :
    window μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS T x =
      terminal μ p hp hn hmass hsym hCK r C hC hu γ hγ h2γr hD T x := by
  by_cases hT : 0 < T
  · simp only [terminal, dite_eq_left hT]
    exact window_eq_temporal μ p hp hn hmass hsym hCK hcont r C hC hu
      γ hγ h2γr hD S hS T hT hTS x
  · simp only [terminal, dite_eq_right hT]
    apply Lp.ext
    filter_upwards [window_ae μ p hp hn hmass hsym hCK hcont r C hC hu
      γ hγ h2γr hD S hS T x, ae_restrict_mem measurableSet_Ioi,
      Lp.coeFn_zero H 2 TemporalNoise.timeMeasure] with s hw hs hz
    rw [hw, hz]
    have hwin : T - s ∉ Ioo (0 : ℝ) S := by
      intro h
      exact hT (lt_trans hs (sub_pos.mp h.1))
    simp only [RieszWindowRows.raw, dite_eq_right hwin, Pi.zero_apply]

include hcont in
/-- Original positive-order terminal kernels are genuinely jointly L² continuous through zero. -/
theorem continuous_terminal :
    Continuous (fun q : ℝ × X ↦
      terminal μ p hp hn hmass hsym hCK r C hC hu γ hγ h2γr hD q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  let S := max q₀.1 0 + 1
  have hS : 0 < S := by dsimp only [S]; linarith [le_max_right q₀.1 0]
  have hqS : q₀.1 < S := by dsimp only [S]; linarith [le_max_left q₀.1 0]
  apply (continuous_window μ p hp hn hmass hsym hCK hcont r C hC hu
    γ hγ h2γr hD S hS).continuousAt.congr
  filter_upwards [(continuous_fst.tendsto q₀).eventually (eventually_lt_nhds hqS)] with q hq
  exact window_eq_terminal μ p hp hn hmass hsym hCK hcont r C hC hu
    γ hγ h2γr hD S hS q.1 hq.le q.2

end BCCK.RieszTerminalKernelContinuity
