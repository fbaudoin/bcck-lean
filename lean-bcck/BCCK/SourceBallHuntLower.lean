module

public import BCCK.BallHuntNearDiagonal
public import BCCK.SourceBallExitInterior

/-! # Original-source killed-law lower bound from the actual exit error

The structural time ratio precedes all starting points, geometry and endpoints.
Initial inside-state information is derived under the original law. The actual
killed measure is identified by the proved Hunt identity, never assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceBallHuntLower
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
/-- Actual original-source all-point lower density with structural constants before geometry. -/
theorem lower_bound (hr : 0 ≤ r) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t →
      ∀ δ > 0, ∀ v, dist x z < R → δ ≤ R - dist v z →
      (t : ℝ) ≤ θ * δ ^ dw → dist x v ^ dw ≤ (t : ℝ) →
        ENNReal.ofReal ((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) ≤
          BallHuntDensity.lawDensity (P x) p B x z R t v := by
  obtain ⟨θ, hθ, hθ1, hbound⟩ := BallHuntNearDiagonal.lower_bound (Ω := Ω)
    p r dw c C hr hdw hcv hCv hlower hupper
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro x z R t ht δ hδ v hx hsep htime hnear
  exact hbound (P x) inferInstance ℱ B hadapt x z R t ht (hc x)
    (SourceBallExitInterior.starts_inside μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper x z R hx) δ hδ v hsep htime hnear

variable [SecondCountableTopology X] [SFinite μ]
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hn in
/-- The PROVED original killed-law identity yields a genuine lower probability measure. -/
theorem measure_lower_bound (hr : 0 ≤ r) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t →
      ∀ δ > 0, ∀ A : Set X, MeasurableSet A → dist x z < R →
      A ⊆ Metric.ball z R → (∀ v ∈ A, δ ≤ R - dist v z) →
      (t : ℝ) ≤ θ * δ ^ dw → (∀ v ∈ A, dist x v ^ dw ≤ (t : ℝ)) →
        ENNReal.ofReal ((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) * μ A ≤
          BallKilledLaw.law (P x) B z R t A := by
  obtain ⟨θ, hθ, hθ1, hbound⟩ :=
    lower_bound μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hr
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro x z R t ht δ hδ A hA hx hinside hgap htime hnear
  have hid := BallHuntDensity.source_law_identity P ℱ B hadapt hsmp x z R t ht
    (hc x) μ p hp hn hlaw r dw c C hdw hcv hCv hlower hupper hx
  have heq : BallKilledLaw.law (P x) B z R t A =
      ∫⁻ v in A, BallHuntDensity.lawDensity (P x) p B x z R t v ∂μ := by
    rw [← hid, withDensity_apply _ hA, Measure.restrict_restrict hA,
      inter_eq_left.mpr hinside]
  rw [heq]
  calc
    _ = ∫⁻ _ in A, ENNReal.ofReal ((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) ∂μ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with v hv
      exact hbound x z R t ht δ hδ v hx (hgap v hv) htime (hnear v hv)

end BCCK.SourceBallHuntLower
