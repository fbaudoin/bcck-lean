module
public import BCCK.HeatObservedWeights
public import BCCK.WhiteScalarTerms
public import BCCK.ColoredTermLinearity

/-! # Exact original stochastic heat increment decomposition -/
@[expose] public section
open Set Filter MeasureTheory
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.HeatStochasticDecomposition
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]
  (p : ℝ → X → X → ℝ) (U : (ℝ × Ω) × X → ℝ)

local notation "W" => fun g ↦ RandomCovarianceEnergy.temporalWeighted g U
local notation "endHeat" => AdditiveHeatConvolution.kernel p
local notation "spaceHeat" => HeatIncrementWeights.space p
local notation "timeHeat" => HeatIncrementWeights.time p
local notation "shortHeat" => HeatIncrementWeights.short p

omit [MeasurableSpace X] in
/-- Increasing the deterministic finite observation window preserves the same supported coefficient. -/
theorem supported_mono {G : ℝ × X → ℝ} {t T : ℝ} (h : HeatObservedWeights.Supported G t) (hT : t ≤ T) :
    HeatObservedWeights.Supported G T :=
  fun a ha z ↦ h a (fun ht ↦ ha ⟨ht.1,ht.2.trans_le hT⟩) z

section White
variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
local notation "Term" => WhiteScalarTerms.Term μ D
local notation "V" => WhiteScalarTerms.value basis

omit [SigmaFinite μ] in
/-- A supported original white term reads the actual deterministic weight times the source field. -/
theorem white_read (e : Term) (G : ℝ × X → ℝ)
    (he : e.field = (W) G) (hs : HeatObservedWeights.Supported G e.horizon)
    (q : (ℝ≥0 × Ω) × X) :
    WhiteScalarTerms.physical e q = (W) G (WhiteScalarProduct.timeMap q) := by
  unfold WhiteScalarTerms.physical WhiteScalarProduct.physical WhiteScalarProduct.cutoff
  rw [he]
  change
    (if (q.1.1 : ℝ) ≤ (e.horizon : ℝ) then (W) G (WhiteScalarProduct.timeMap q) else 0) = _
  have ht : ((q.1.1 : ℝ) ≤ (e.horizon : ℝ)) ↔ q.1.1 ≤ e.horizon := by norm_cast
  simpa only [ht, WhiteScalarProduct.timeMap] using
    HeatObservedWeights.white_read U G e.horizon hs q.1.1 q.1.2 q.2

/-- Exact three-term original white Itô splitting, with each term on its own original horizon. -/
theorem white (t s : ℝ≥0) (x y : X) (l e a b c : Term)
    (hl : l.field = (W) (endHeat t x)) (he : e.field = (W) (endHeat s y))
    (ha : a.field = (W) (spaceHeat t x y)) (hb : b.field = (W) (timeHeat t s y))
    (hc : c.field = (W) (shortHeat t s y))
    (htl : t ≤ l.horizon) (hse : s ≤ e.horizon) (hta : t ≤ a.horizon)
    (hsb : s ≤ b.horizon) (htc : t ≤ c.horizon) :
    (fun ω ↦ V l ω - V e ω) =ᵐ[P] (fun ω ↦ V a ω + V b ω + V c ω) := by
  apply WhiteScalarTerms.value_sub_eq_add_three
  apply Eventually.of_forall
  intro z
  rw [white_read μ U D l _ hl (supported_mono (HeatObservedWeights.terminal_supported p t x) htl),
    white_read μ U D e _ he (supported_mono (HeatObservedWeights.terminal_supported p s y) hse),
    white_read μ U D a _ ha (supported_mono (HeatObservedWeights.space_supported p t x y) hta),
    white_read μ U D b _ hb (supported_mono (HeatObservedWeights.time_supported p t s y) hsb),
    white_read μ U D c _ hc (supported_mono (HeatObservedWeights.short_supported p t s y) htc)]
  exact HeatObservedWeights.decomposition p U t s x y (WhiteScalarProduct.timeMap z)
end White

section Colored
open scoped ENNReal
variable {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
local notation "Term" => ColoredScalarTerms.Term μ hK D
local notation "V" => ColoredScalarTerms.value basis

/-- Reading a supported colored scalar term leaves the same original spatial field. -/
theorem colored_read (e : Term) (G : ℝ × X → ℝ)
    (he : e.field = (W) G) (hs : HeatObservedWeights.Supported G e.horizon)
    (q : ℝ≥0 × Ω) (z : X) :
    ColoredTermLinearity.observed e q z = (W) G (((q.1 : ℝ),q.2),z) := by
  unfold ColoredTermLinearity.observed
  rw [he]
  by_cases h : 0 < q.1 ∧ q.1 ≤ e.horizon
  · rw [ite_eq_left h]
  · simpa only [ite_eq_right h,Pi.zero_apply] using
      HeatObservedWeights.colored_read U G e.horizon hs q.1 q.2 z

/-- Exact three-term original colored Itô splitting, with the true signed covariance completion. -/
theorem colored (t s : ℝ≥0) (x y : X) (l e a b c : Term)
    (hl : l.field = (W) (endHeat t x)) (he : e.field = (W) (endHeat s y))
    (ha : a.field = (W) (spaceHeat t x y)) (hb : b.field = (W) (timeHeat t s y))
    (hc : c.field = (W) (shortHeat t s y))
    (htl : t ≤ l.horizon) (hse : s ≤ e.horizon) (hta : t ≤ a.horizon)
    (hsb : s ≤ b.horizon) (htc : t ≤ c.horizon) :
    (fun ω ↦ V l ω - V e ω) =ᵐ[P] (fun ω ↦ V a ω + V b ω + V c ω) := by
  apply ColoredTermLinearity.value_sub_eq_add_three
  intro q z
  rw [colored_read μ U hK D l _ hl (supported_mono (HeatObservedWeights.terminal_supported p t x) htl),
    colored_read μ U hK D e _ he (supported_mono (HeatObservedWeights.terminal_supported p s y) hse),
    colored_read μ U hK D a _ ha (supported_mono (HeatObservedWeights.space_supported p t x y) hta),
    colored_read μ U hK D b _ hb (supported_mono (HeatObservedWeights.time_supported p t s y) hsb),
    colored_read μ U hK D c _ hc (supported_mono (HeatObservedWeights.short_supported p t s y) htc)]
  exact HeatObservedWeights.decomposition p U t s x y (((q.1 : ℝ),q.2),z)
end Colored

end BCCK.HeatStochasticDecomposition
