module

public import BCCK.BallExitKernel

/-! # Genuine nonnegative pairings of the original extended exit measure

Tonelli identifies the ACTUAL density-defined positive measure against every
nonnegative measurable test. Infinite values are retained on both sides; this
is not a default real-integral formula or an assumed killed-kernel identity.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallExitKernelPairing
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- Actual extended exit-measure pairings equal the original exit-event heat-row pairings. -/
theorem lintegral (μ : Measure X) [SFinite μ] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (z : X) (R : ℝ) (t : ℝ≥0)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω)) (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g v ∂BallExitKernel.measure μ Q p B z R t) =
      ∫⁻ ω in BallExitKernel.before Q B z R t,
        (∫⁻ v, BallExitKernel.weight Q p B z R t (ω, v) * g v ∂μ) ∂Q.completion := by
  let E := BallExitKernel.before Q B z R t
  have hw := BallExitKernel.measurable_weight Q ℱ B hadapt z R t hc p hp
  have hd := BallExitKernel.measurable_density Q ℱ B hadapt z R t hc p hp
  rw [BallExitKernel.measure, lintegral_withDensity_eq_lintegral_mul μ hd hg]
  have he : (∫⁻ v, (BallExitKernel.density Q p B z R t * g) v ∂μ) =
      ∫⁻ v, ∫⁻ ω in E, BallExitKernel.weight Q p B z R t (ω, v) * g v ∂Q.completion ∂μ := by
    apply lintegral_congr
    intro v
    exact (lintegral_mul_const (g v) (hw.comp measurable_prodMk_right)).symm
  rw [he]
  exact lintegral_lintegral_swap (μ := μ) (ν := Q.completion.restrict E)
    (f := fun v ω ↦ BallExitKernel.weight Q p B z R t (ω, v) * g v)
    (((hw.mul (hg.comp measurable_snd)).comp measurable_swap).aemeasurable)

end BCCK.BallExitKernelPairing
