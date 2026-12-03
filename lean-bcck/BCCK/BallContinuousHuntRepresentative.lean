module

public import BCCK.SourceBallErrorNonnegative
public import BCCK.BallHuntDensity

/-! # A genuine continuous interior representative of the original killed density

The UNTRUNCATED original heat minus literal integrable exit error is continuous
and nonnegative at every interior endpoint. Its density measure is the ACTUAL
original killed path law. This establishes endpoint continuity for each fixed
starting point; it does not assert joint starting-point continuity, symmetry,
killed Chapman–Kolmogorov or the canonical killed semigroup identification.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallContinuousHuntRepresentative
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

  (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ z : X, ∀ s > 0, ENNReal.ofReal (cV * s ^ dh) ≤ μ (Metric.ball z s))
  (hvolU : ∀ z : X, ∀ s > 0, μ (Metric.ball z s) ≤ ENNReal.ofReal (CV * s ^ dh))

/-- Literal UNTRUNCATED original heat minus the actual original residual-time exit integral. -/
def kernel (Q : Measure Ω) (p : ℝ → X → X → ℝ) (B : ℝ≥0 → Ω → X)
    (x z : X) (R : ℝ) (t : ℝ≥0) (v : X) : ℝ :=
  p t x v - ∫ ω in BallExitKernel.before Q B z R t,
    BallExitRealError.value Q B z R t p v ω ∂Q.completion

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hn hcV hvolL hvolU in
/-- Source data prove interior continuity, nonnegativity and exact ORIGINAL killed-law density. -/
theorem source_properties (hr : 0 ≤ r) (x z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hx : dist x z < R) :
    ContinuousOn (kernel (P x) p B x z R t) (Metric.ball z R) ∧
    (∀ v ∈ Metric.ball z R, 0 ≤ kernel (P x) p B x z R t v) ∧
    (μ.restrict (Metric.ball z R)).withDensity
      (fun v ↦ ENNReal.ofReal (kernel (P x) p B x z R t v)) =
        BallKilledLaw.law (P x) B z R t := by
  have : SigmaFinite μ := AhlforsMeasure.sigmaFinite z dh CV hvolU
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors z dh cV CV hcV hvolL hvolU
  have hstart := SourceBallExitInterior.starts_inside μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper x z R hx
  have hE := BallExitErrorContinuity.continuousOn (P x) ℱ B hadapt z R t (hc x) hstart
    p hp hn r dw (1 / (dw - 1)) c C hr (zero_lt_one.trans hdw)
    (one_div_pos.mpr (sub_pos.mpr hdw)) hcv hCv hupper
  have hheat : Continuous (fun v ↦ p t x v) := by
    have hh := (PositiveTimeHeat.continuous_slice p hp t ht).comp
      ((show Continuous (fun _ : X ↦ x) from continuous_const).prodMk continuous_id)
    simpa only [Function.comp_def, id_eq, PositiveTimeHeat.zeroExtend,
      show 0 < (t : ℝ) from ht, ite_eq_left] using hh
  refine ⟨hheat.continuousOn.sub hE, ?_, ?_⟩
  · intro v hv
    exact sub_nonneg.mpr (SourceBallErrorNonnegative.source_integral_le_heat
      μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hn
      dh cV CV hcV hvolL hvolU hr x z R t ht hx v hv)
  · have hconv : (fun v ↦ ENNReal.ofReal (kernel (P x) p B x z R t v)) =ᵐ[
        μ.restrict (Metric.ball z R)] BallHuntDensity.lawDensity (P x) p B x z R t := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv
      have hi := BallExitRealError.source_ofReal_integral ℱ B hadapt z R t p hp hn
        μ P hsmp hc r dw c C hr hdw hcv hCv hlaw hlower hupper x v hx hv
      have hnE := integral_nonneg_of_ae
        (BallExitRealError.value_nonneg (P x) ℱ B hadapt z R t (hc x) p hn v)
      rw [kernel, ENNReal.ofReal_sub _ hnE, hi]
      rfl
    rw [withDensity_congr_ae hconv]
    exact BallHuntDensity.source_law_identity P ℱ B hadapt hsmp x z R t ht
      (hc x) μ p hp hn hlaw r dw c C hdw hcv hCv hlower hupper hx

end BCCK.BallContinuousHuntRepresentative
