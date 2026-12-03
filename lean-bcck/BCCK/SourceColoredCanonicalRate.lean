module

public import BCCK.ColoredCanonicalQuantitativeRate
public import BCCK.SourceStrongMarkovData
public import BCCK.SourceHeatGeneratorIdentification
public import BCCK.DiffusionInitialState

/-! # Canonical positive-order Lyapunov rates from the original source components -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceColoredCanonicalRate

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
  (hdw : 2 ≤ dw) (γ : ℝ) (hγ : 0 < γ) (hAdm : Parameters.Admissible dh dw γ)
  (hCμ : 0 < Cμ)
  {ν : Measure Ω} [ν.IsComplete] {ι : Type*}

local notation "k" => PositiveTimeHeat.zeroExtend p
local notation "trans" => SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
local notation "heat" => SourceHeatKernelProperties.of_source_components μ o dh dw cμ Cμ hcμ
  hlower hupper p hp cH CH hcH hCH hl hu s trans
local notation "Σμ" => AhlforsMeasure.sigmaFinite o dh Cμ hupper
local notation "SC" => AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper

include hAdm hdw in
theorem range : 2*γ < dh/dw ∧ 0 < 1+2*γ-dh/dw := by
  have hr := (Parameters.admissible_iff (show 0 < dw by linarith)).mp hAdm
  exact ⟨hr.2.1,sub_pos.mpr hr.2.2⟩

local notation "hr₁" => And.left (range dh dw hdw γ hAdm)
local notation "hr₂" => And.right (range dh dw hdw γ hAdm)

include hadapt hcontinuous hAdm hdw hγ hCμ in
/-- Exact quantitative real-order bounds and universality for the actual constructed
colored solution from the original heat, diffusion, measure and noise data. -/
theorem bounds :
    letI : SigmaFinite μ := Σμ
    letI : SecondCountableTopology X := SC
    ∀ (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ k (heat).measurable) Ω ν)
      (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ k (heat).measurable))),
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ β > 0, ∀ q ≥ 1, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      (∀ (x : X) (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ),
        0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
        Tendsto (fun t ↦ Real.log (∫ ω,
          (ColoredChaosJointField.field μ k heat (dh/dw) CH
            (fun t ht x y ↦ by
              rw [PositiveTimeHeat.zeroExtend_of_pos p ht]
              exact SubGaussianKernelBounds.uniform_upper p (dh/dw) dw cH CH
                hcH.le hCH.le (fun t ht x y ↦ by simpa only [neg_div] using hu t ht x y) t ht x y)
            γ hγ hr₁ hCH.le hr₂ u₀ hu₀ hb β D basis ((t,x),ω))^q ∂ν)/t) atTop (𝓝 ℓ)) ∧
      (1 < q → K₁*q*(β^2*(q-1))^(dw/((1+2*γ)*dw-dh)) ≤ ℓ) ∧
      (2 ≤ q → ℓ ≤ K₂*q*(β^2*(q-1))^(dw/((1+2*γ)*dw-dh))) := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  intro D basis
  have hp' : ContinuousOn (fun a : ℝ × (X × X) ↦ k a.1 a.2.1 a.2.2) {a | 0 < a.1} :=
    hp.congr (fun a ha ↦ PositiveTimeHeat.zeroExtend_of_pos p ha _ _)
  have hlaw' (t : ℝ≥0) (ht : 0 < t) (x : X) (E : Set X) (hE : MeasurableSet E) :
      (P x).real (B t ⁻¹' E) = ∫ z in E, k t x z ∂μ := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (NNReal.coe_pos.mpr ht)] using hlaw t ht x E hE
  have hl' (t : ℝ) (ht : 0 < t) (x y : X) : cH*t^(-(dh/dw)) *
      Real.exp (-(CH*(dist x y^dw/t)^(1/(dw-1)))) ≤ k t x y := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht, neg_div] using hl t ht x y
  have hu' (t : ℝ) (ht : 0 < t) (x y : X) : k t x y ≤ CH*t^(-(dh/dw)) *
      Real.exp (-(cH*(dist x y^dw/t)^(1/(dw-1)))) := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht, neg_div] using hu t ht x y
  have hdw' := lt_of_lt_of_le one_lt_two hdw
  have hstart (x : X) : ∀ᵐ ω ∂P x, B 0 ω = x :=
    DiffusionInitialState.startsAt_ae μ p trans (dh/dw) dw cH CH hdw' hcH hCH
      (by simpa only [neg_div] using hl) (by simpa only [neg_div] using hu) x (hcontinuous x)
  have hstrong := StrongMarkovStateProperty.finiteStoppingState_of_joint P ℱ B hB hsmp
  have hd : dw*(dh/dw) = dh := by field_simp
  exact ColoredCanonicalQuantitativeRate.bounds μ k heat (SourceHeatGeneratorIdentification.zeroExtendData μ p s)
    P B hB hp' hlaw' ℱ hadapt hstrong hcontinuous hstart (dh/dw) dw cH CH hdw' hcH hCH
    γ hγ hr₁ hr₂ hl' hu' D basis dh Cμ cμ hCμ hcμ hlower hupper hd hAdm o

end BCCK.SourceColoredCanonicalRate
