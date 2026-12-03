module

public import BCCK.BallExitErrorContinuity
public import BCCK.SourceBallHunt
public import BCCK.AhlforsSeparability
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Actual untruncated interior Hunt difference is nonnegative

The proved original Hunt measure identity gives the exit-density comparison
a.e. Interior continuity and positivity of the original spatial measure on
open sets upgrade it to EVERY interior endpoint. The final adapter derives
all support and sigma-finiteness requirements from original Ahlfors bounds.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceBallErrorNonnegative
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (P : X → Measure Ω)
  [∀ x, IsProbabilityMeasure (P x)] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))

  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)

section FullSupport
variable [SecondCountableTopology X] [SigmaFinite μ] [Measure.IsOpenPosMeasure μ]

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hn in
/-- The literal original exit integral is below original heat at EVERY interior endpoint. -/
theorem integral_le_heat (hr : 0 ≤ r) (x z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hx : dist x z < R) (v : X) (hv : dist v z < R) :
    (∫ ω in BallExitKernel.before (P x) B z R t,
      BallExitRealError.value (P x) B z R t p v ω ∂(P x).completion) ≤ p t x v := by
  let E : X → ℝ := fun w ↦ ∫ ω in BallExitKernel.before (P x) B z R t,
    BallExitRealError.value (P x) B z R t p w ω ∂(P x).completion
  let D := BallExitKernel.density (P x) p B z R t
  let H : X → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (p t x w)
  have hball : MeasurableSet (Metric.ball z R) := Metric.isOpen_ball.measurableSet
  have hD : Measurable D := BallExitKernel.measurable_density
    (P x) ℱ B hadapt z R t (hc x) p hp
  have hHunt := SourceBallHunt.source_measure_identity P ℱ B hadapt hsmp x z R t ht
    (hc x) μ p hp hn hlaw r dw c C hdw hcv hCv hlower hupper hx
  have hmeasure : (μ.restrict (Metric.ball z R)).withDensity D ≤
      (μ.restrict (Metric.ball z R)).withDensity H := by
    rw [← restrict_withDensity hball, ← restrict_withDensity hball]
    change (BallExitKernel.measure μ (P x) p B z R t).restrict (Metric.ball z R) ≤
      (HeatL2Operator.rowMeasure μ (p t) x).restrict (Metric.ball z R)
    rw [hHunt]
    exact Measure.le_add_left le_rfl
  have haeD : D ≤ᵐ[μ.restrict (Metric.ball z R)] H := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hD
    intro A hA _hfin
    rw [← withDensity_apply D hA, ← withDensity_apply H hA]
    exact hmeasure A
  have hae : E ≤ᵐ[μ.restrict (Metric.ball z R)] (fun w ↦ p t x w) := by
    filter_upwards [haeD, ae_restrict_mem hball] with w hw hwball
    have hconv := BallExitRealError.source_ofReal_integral ℱ B hadapt z R t p hp hn
      μ P hsmp hc r dw c C hr hdw hcv hCv hlaw hlower hupper x w hx hwball
    change ENNReal.ofReal (E w) = D w at hconv
    rw [← hconv] at hw
    exact (ENNReal.ofReal_le_ofReal_iff (hn _ ht x w)).mp hw
  have hstart := SourceBallExitInterior.starts_inside μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper x z R hx
  have hE : ContinuousOn E (Metric.ball z R) :=
    BallExitErrorContinuity.continuousOn (P x) ℱ B hadapt z R t (hc x) hstart p hp hn
      r dw (1 / (dw - 1)) c C hr (zero_lt_one.trans hdw)
      (one_div_pos.mpr (sub_pos.mpr hdw)) hcv hCv hupper
  have hheat : Continuous (fun w ↦ p t x w) := by
    have hh := (PositiveTimeHeat.continuous_slice p hp t ht).comp
      ((show Continuous (fun _ : X ↦ x) from continuous_const).prodMk continuous_id)
    simpa only [Function.comp_def, id_eq, PositiveTimeHeat.zeroExtend,
      show 0 < (t : ℝ) from ht, ite_eq_left] using hh
  have heq : (fun w ↦ max (E w) (p t x w)) =ᵐ[μ.restrict (Metric.ball z R)]
      (fun w ↦ p t x w) := hae.mono (fun _ hw ↦ max_eq_right hw)
  have hall := Measure.eqOn_open_of_ae_eq heq Metric.isOpen_ball (hE.sup hheat.continuousOn)
    hheat.continuousOn
  exact (le_max_left (E v) (p t x v)).trans_eq (hall hv)

end FullSupport
variable (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ z : X, ∀ s > 0, ENNReal.ofReal (cV * s ^ dh) ≤ μ (Metric.ball z s))
  (hvolU : ∀ z : X, ∀ s > 0, μ (Metric.ball z s) ≤ ENNReal.ofReal (CV * s ^ dh))

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hn hcV hvolL hvolU in
/-- Original Ahlfors bounds discharge ALL support/countability/finiteness adapters. -/
theorem source_integral_le_heat (hr : 0 ≤ r) (x z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hx : dist x z < R) (v : X) (hv : dist v z < R) :
    (∫ ω in BallExitKernel.before (P x) B z R t,
      BallExitRealError.value (P x) B z R t p v ω ∂(P x).completion) ≤ p t x v := by
  have : SigmaFinite μ := AhlforsMeasure.sigmaFinite z dh CV hvolU
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors z dh cV CV hcV hvolL hvolU
  have : Measure.IsOpenPosMeasure μ := by
    constructor
    intro U hU hUne
    obtain ⟨w, hw⟩ := hUne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w hw
    have hpos : 0 < μ (Metric.ball w ε) :=
      (ENNReal.ofReal_pos.mpr (mul_pos hcV (Real.rpow_pos_of_pos hε _))).trans_le
        (hvolL w ε hε)
    exact (hpos.trans_le (measure_mono hball)).ne'
  exact integral_le_heat μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper
    hp hn hr x z R t ht hx v hv

end BCCK.SourceBallErrorNonnegative
