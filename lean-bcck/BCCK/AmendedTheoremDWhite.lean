module
public import BCCK.SourceWhiteIntermittency
public import BCCK.SourceWhiteRateUpper

/-! # Theorem D at order zero

Bundles the white branch of Theorem D under the source assumptions: constants `K₁, K₂ > 0`
chosen before the coupling and the moment order, and, for every `β > 0`, the common rate
`Λ β` of all original white mild solutions (which form the amended class at order zero) with
`Λ β 1 = 0`, `q ↦ Λ β q / q` strictly increasing on `[1,∞)` and divergent, the lower bound for
`q > 1` and the upper bound for `q ≥ 2`.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace BCCK.AmendedTheoremDWhite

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

local notation "k" => PositiveTimeHeat.zeroExtend p
local notation "trans" => SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
local notation "heat" => SourceWhiteMild.kernel_properties μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s trans
local notation "Σμ" => AhlforsMeasure.sigmaFinite o dh Cμ hupper
local notation "SC" => AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
set_option quotPrecheck false in
local notation "Sol" => fun u₀ ↦
  letI : SigmaFinite μ := Σμ
  letI : SecondCountableTopology X := SC
  WhiteMildCompetitor.Solution μ k (heat).measurable D basis u₀ β
local notation "Λ" => fun b q ↦ SourceWhiteRateFamily.rate μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis q

/-- **Theorem D, order zero.** -/
theorem main : ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ β > 0,
    Λ β 1 = 0 ∧ StrictMonoOn (fun q ↦ Λ β q / q) (Ici 1) ∧
    Tendsto (fun q ↦ Λ β q / q) atTop atTop ∧
    (∀ q > 1, K₁*q*(β^2*(q-1))^(dw/(dw-dh)) ≤ Λ β q) ∧
    (∀ q ≥ 2, Λ β q ≤ K₂*q*(β^2*(q-1))^(dw/(dw-dh))) ∧
    ∀ q ≥ 1, ∀ (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ⊤ μ →
      0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
      letI : SigmaFinite μ := Σμ
      letI : SecondCountableTopology X := SC
      ∀ (v : WhiteMildCompetitor.Solution μ k (heat).measurable D basis u₀ β) (x : X),
      Tendsto (fun t : ℝ ↦ Real.log (∫ ω, v.value ((t.toNNReal,x),ω)^q ∂ν)/t)
        atTop (𝓝 (Λ β q)) := by
  obtain ⟨K₁, hK₁, hlow⟩ := SourceWhiteIntermittency.lower_scaling μ o dh dw cμ Cμ hcμ hlower
    hupper p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec hCμ
    D basis
  obtain ⟨K₂, hK₂, hup⟩ := SourceWhiteRateUpper.upper_scaling μ o dh dw cμ Cμ hcμ hlower
    hupper p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec hCμ
    D basis
  refine ⟨K₁, K₂, hK₁, hK₂, fun β hβ ↦ ⟨?_, ?_, ?_, fun q hq ↦ hlow β hβ q hq,
    fun q hq ↦ hup β hβ q hq, fun q hq ↦ ?_⟩⟩
  · exact SourceWhiteRateFamily.rate_one μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
      hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis
  · exact SourceWhiteIntermittency.strictMonoOn μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
      hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis hβ
  · exact SourceWhiteIntermittency.tendsto_normalized μ o dh dw cμ Cμ hcμ hlower hupper p hp
      cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis hβ
  · exact (SourceWhiteRateFamily.rate_spec μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
      hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis q hq).2

end BCCK.AmendedTheoremDWhite
