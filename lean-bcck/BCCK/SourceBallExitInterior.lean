module

public import BCCK.BallExitInteriorBound
public import BCCK.SourceStrongMarkovData
public import BCCK.DiffusionInitialState

/-! # Actual original-source interior exit-density bounds

The actual original initial-state/inside-start facts are DERIVED from original
two-sided heat bounds, transition laws and a.e. paths. Structural constants are
chosen before every starting point, ball, horizon, gap and endpoint. No finite
exit density, boundary-location or killed-kernel conclusion is supplied.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceBallExitInterior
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

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper in
/-- The actual original process starts inside the ball under its SAME starting law. -/
theorem starts_inside (x z : X) (R : ℝ) (hx : dist x z < R) :
    ∀ᵐ ω ∂P x, dist (B 0 ω) z < R := by
  let d := SourceStrongMarkovData.transitionData μ p P ℱ B
    (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hlaw hsmp
  have h0 := DiffusionInitialState.startsAt_ae μ p d r dw c C hdw hcv hCv hlower hupper x (hc x)
  change ∀ᵐ ω ∂P x, B 0 ω = x at h0
  filter_upwards [h0] with ω hω
  simpa only [hω] using hx

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper in
/-- Structural constants precede all starting points, balls, horizons, gaps and endpoints. -/
theorem uniform_bound (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x z : X) (R : ℝ) (t : ℝ≥0), ∀ δ > 0, ∀ v,
      dist x z < R → δ ≤ R - dist v z →
        BallExitKernel.density (P x) p B z R t v ≤ ENNReal.ofReal (K * δ ^ (-(dw * r))) := by
  obtain ⟨K, hK, hbound⟩ := BallExitInteriorBound.uniform_bound (Ω := Ω) p r dw (1 / (dw - 1)) c C
    (zero_lt_one.trans hdw) (one_div_pos.mpr (sub_pos.mpr hdw)) hcv hCv hupper hr
  refine ⟨K, hK, ?_⟩
  intro x z R t δ hδ v hx hsep
  exact hbound (P x) inferInstance ℱ B hadapt z R t (hc x)
    (starts_inside μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper x z R hx)
    δ hδ v hsep

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper in
/-- Actual exit density is finite at every interior point, derived before real conversion. -/
theorem finite_inside (hr : 0 ≤ r) (x z : X) (R : ℝ) (t : ℝ≥0) (v : X)
    (hx : dist x z < R) (hv : dist v z < R) : BallExitKernel.density (P x) p B z R t v < ∞ := by
  obtain ⟨K, _hK, hbound⟩ :=
    uniform_bound μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hr
  exact (hbound x z R t (R - dist v z) (sub_pos.mpr hv) v hx le_rfl).trans_lt
    ENNReal.ofReal_lt_top

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper in
/-- The genuine small-time source exit error keeps the exponentially small interior gap. -/
theorem small_time_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t → ∀ δ > 0, ∀ v,
      dist x z < R → δ ≤ R - dist v z → (t : ℝ) ≤ δ ^ dw →
        BallExitKernel.density (P x) p B z R t v ≤ ENNReal.ofReal
          (K * δ ^ (-(dw * r)) * Real.exp (-(c / 2) * (δ ^ dw / t) ^ (1 / (dw - 1)))) := by
  obtain ⟨K, hK, hbound⟩ :=
    BallExitInteriorBound.small_time_bound (Ω := Ω) p r dw (1 / (dw - 1)) c C
    (zero_lt_one.trans hdw) (one_div_pos.mpr (sub_pos.mpr hdw)) hcv hCv hupper
  refine ⟨K, hK, ?_⟩
  intro x z R t ht δ hδ v hx hsep htime
  exact hbound (P x) inferInstance ℱ B hadapt z R t ht (hc x)
    (starts_inside μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper x z R hx)
    δ hδ v hsep htime

end BCCK.SourceBallExitInterior
