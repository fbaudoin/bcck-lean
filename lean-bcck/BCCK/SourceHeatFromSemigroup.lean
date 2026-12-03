module

public import BCCK.SourceHeatKernelComposition

/-! # Pointwise transition identities from conservative heat semigroups -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace BCCK.SourceHeatFromSemigroup

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hcμ : 0 < cμ)
  (hlower : ∀ x : X, ∀ R : ℝ, 0 < R →
    ENNReal.ofReal (cμ * R ^ dh) ≤ μ (Metric.ball x R))
  (hupper : ∀ x : X, ∀ R : ℝ, 0 < R →
    μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ * R ^ dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t ^ (-dh / dw) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-dh / dw) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (hm : ∀ t > 0, (fun x ↦ ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) =ᵐ[μ] fun _ ↦ 1)
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "p⁺" => PositiveTimeHeat.zeroExtend p

include s in
/-- Extending the positive-time density by zero keeps the same heat operators and generator. -/
def zeroExtendSemigroup : SourceHeatKernelProperties.SemigroupData μ p⁺ where
  operator := s.operator
  comp := s.comp
  zero := s.zero
  continuous := s.continuous
  generator := s.generator
  selfadjoint := s.selfadjoint
  graph := s.graph
  kernel t ht f := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos _ (NNReal.coe_pos.mpr ht)] using
      s.kernel t ht f

include hp in
omit [MeasurableSpace X] [BorelSpace X] in
theorem zeroExtend_continuous :
    ContinuousOn (fun q : ℝ × (X × X) ↦ p⁺ q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  apply hp.congr
  intro q hq
  exact (PositiveTimeHeat.zeroExtend_of_pos p hq q.2.1 q.2.2)

include o hcμ hlower hupper hp hdw hc hC hl hu hm s in
/-- The symmetric, normalized, pointwise Chapman–Kolmogorov heat kernel is
derived from the given conservative L² semigroup before constructing a process. -/
theorem properties : SourceHeatKernelProperties.Properties μ p⁺ := by
  have : Measure.IsOpenPosMeasure μ :=
    HeatKernelPointwise.openPos_of_lower μ dh cμ hcμ hlower
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
  have hl' : ∀ t > 0, ∀ x y, c * t ^ (-(dh / dw)) *
      Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y := by
    simpa only [neg_div] using hl
  have hu' : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-(dh / dw)) *
      Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) := by
    simpa only [neg_div] using hu
  have hsymNN := SourceSemigroupKernelSymmetry.symmetric_of_ahlfors
    μ o dh cμ Cμ hcμ hlower hupper s.operator s.comp s.zero s.continuous
    s.generator s.selfadjoint s.graph (fun t : ℝ≥0 ↦ p t)
    (fun t ht ↦ SourceHeatKernelComposition.continuous_slice p hp t ht)
    (fun t ht ↦ ⟨C * (t : ℝ) ^ (-(dh / dw)),
      SourceHeatKernelComposition.uniform_bound p (dh / dw) dw c C hc hC hl' hu' t ht⟩)
    s.kernel
  have hsym (t : ℝ) (ht : 0 < t) (x y : X) : p t x y = p t y x := by
    simpa only [Real.coe_toNNReal t ht.le] using
      hsymNN t.toNNReal (Real.toNNReal_pos.mpr ht) x y
  have hmass := SourceHeatKernelMass.mass μ p hp (dh / dw) dw c C hdw hc hC hl' hu' hm
  have hCK := SourceHeatKernelComposition.chapman μ p hp (dh / dw) dw c C hdw hc hC hl' hu' hm s hsym
  exact ⟨PositiveTimeHeat.measurable p hp,
    fun t _ x y ↦ PositiveTimeHeat.nonneg p
      (SourceHeatKernelMass.nonneg p (dh / dw) dw c C hc hl') t x y,
    PositiveTimeHeat.symmetric p hsym,
    fun t ht x ↦ by simpa only [PositiveTimeHeat.zeroExtend_of_pos _ ht] using hmass t ht x,
    PositiveTimeHeat.chapmanKolmogorov μ p hCK⟩

end BCCK.SourceHeatFromSemigroup
