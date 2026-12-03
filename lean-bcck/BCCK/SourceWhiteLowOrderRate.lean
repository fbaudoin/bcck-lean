module
public import BCCK.SourceWhiteRateUpper
public import BCCK.SourceWhiteRateConvexity
public import BCCK.LowOrderMomentRate

/-! # Subquadratic bounds for the original common white Lyapunov family -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2400000

namespace BCCK.SourceWhiteLowOrderRate
variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hcμ : 0 < cμ)
  (hlower : ∀ x : X, ∀ R : ℝ, 0 < R →
    ENNReal.ofReal (cμ * R ^ dh) ≤ μ (Metric.ball x R))
  (hupper : ∀ x : X, ∀ R : ℝ, 0 < R →
    μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ * R ^ dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (cH CH : ℝ) (hcH : 0 < cH) (hCH : 0 < CH)
  (hl : ∀ t > 0, ∀ x y, cH * t ^ (-dh / dw) *
    Real.exp (-(CH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ CH * t ^ (-dh / dw) *
    Real.exp (-(cH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingConditional P ℱ B)
  (hcontinuous : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t ↦ B t ω))
  (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw) (β : ℝ) (hCμ : 0 < Cμ)
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "Λ" => fun b q ↦ SourceWhiteRateFamily.rate μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis q

/-- Every original white mild solution has the stated subquadratic bound through its common rate. -/
theorem interpolation (q : ℝ) (hq : 1 < q) (hq2 : q < 2) :
    Λ β q ≤ (q-1)*Λ β 2 := by
  apply LowOrderMomentRate.upper_of_convex (Λ β) _ _ q hq hq2.le
  · exact SourceWhiteRateConvexity.convex_rate μ o dh dw cμ Cμ hcμ hlower hupper
      p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous
      hdh hdw hrec β hCμ D basis
  · exact SourceWhiteRateFamily.rate_one μ o dh dw cμ Cμ hcμ hlower hupper
      p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous
      hdh hdw hrec β hCμ D basis

omit β in
/-- The same structural upper coefficient works for all beta and orders between one and two. -/
theorem upper : ∃ K : ℝ, 0 < K ∧ ∀ b > 0, ∀ q ∈ Ioo (1:ℝ) 2,
    Λ b q ≤ 2*K*(q-1)*b^(2*(dw/(dw-dh))) := by
  obtain ⟨K,hK,hupp⟩ := SourceWhiteRateUpper.upper_scaling μ o dh dw cμ Cμ hcμ hlower hupper
    p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous
    hdh hdw hrec hCμ D basis
  refine ⟨K,hK,?_⟩
  intro b hb q hq
  apply LowOrderMomentRate.upper_of_second q b K _ (Λ b q) (Λ b 2) hq.1 hb
  · exact interpolation μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu s P B hB
      ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis q hq.1 hq.2
  · exact hupp b hb 2 le_rfl

end BCCK.SourceWhiteLowOrderRate
