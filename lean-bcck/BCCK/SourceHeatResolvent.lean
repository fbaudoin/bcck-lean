module

public import BCCK.HeatL2C0
public import BCCK.HeatResolventEvolution

/-! # Discharging actual heat-resolvent continuity from the source geometry

The actual original-space Laplace resolvent is constructed with continuity
derived from Ahlfors/Borel/local-compact geometry and literal heat estimates.
This does not identify a supplied Dirichlet generator or its spectral powers.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.SourceHeatResolvent
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (o : X) (dh dw a A c C : ℝ) (ha : 0 < a) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hballLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (a * R ^ dh) ≤ μ (Metric.ball x R))
  (hballUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (A * R ^ dh))
  (hlower : ∀ t > 0, ∀ x y,
    c * t ^ (-(dh / dw)) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y,
    p t x y ≤ C * t ^ (-(dh / dw)) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

local notation "hn" => HeatTailDilation.heat_nonneg p (dh / dw) dw c C hc hlower
local notation "hu" => SubGaussianKernelBounds.uniform_upper p (dh / dw) dw c C hc.le hC.le hupper

include hp hmass hsym hCK o dh dw a A c C ha hdw hc hC hballLower hballUpper hlower hupper

/-- The resolvent's actual continuity interface follows from source geometry and actual CK. -/
theorem orbitContinuous :
    let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
    HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym (dh / dw) C hu := by
  let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
  exact HeatL2C0.continuous_orbit_of_ahlfors μ p hp hmass hsym hCK o dh dw a A c C ha hdw hc hC
    hballLower hballUpper hlower hupper

/-- Actual bounded Laplace resolvent of the source kernel, with no remaining C0 premise. -/
def operator : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
  exact HeatLaplaceResolvent.operator μ p hp hn hmass hsym (dh / dw) C hu
    (orbitContinuous μ p hp hmass hsym hCK o dh dw a A c C ha hdw hc hC
      hballLower hballUpper hlower hupper)

/-- The source-derived actual resolvent is a positive selfadjoint injective contraction of dense range. -/
theorem properties :
    let R := operator μ p hp hmass hsym hCK o dh dw a A c C ha hdw hc hC
      hballLower hballUpper hlower hupper
    ‖R‖ ≤ 1 ∧ IsSelfAdjoint R ∧ R.IsPositive ∧ Function.Injective R ∧ DenseRange R := by
  let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
  let hcont := orbitContinuous μ p hp hmass hsym hCK o dh dw a A c C ha hdw hc hC
    hballLower hballUpper hlower hupper
  exact ⟨HeatLaplaceResolvent.norm_operator_le μ p hp hn hmass hsym (dh / dw) C hu hcont,
    HeatLaplaceResolvent.isSelfAdjoint_operator μ p hp hn hmass hsym (dh / dw) C hu hcont,
    HeatLaplaceResolvent.isPositive_operator μ p hp hn hmass hsym (dh / dw) C hu hCK hcont,
    HeatLaplaceResolvent.injective_operator μ p hp hn hmass hsym (dh / dw) C hu hCK hcont,
    HeatLaplaceResolvent.denseRange_operator μ p hp hn hmass hsym (dh / dw) C hu hCK hcont⟩

end BCCK.SourceHeatResolvent
