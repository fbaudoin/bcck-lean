module

public import BCCK.WhiteLyapunovRate
public import BCCK.SourceWhiteMildPositivity

/-! # Common real-order Lyapunov exponents under the original white source components -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceWhiteLyapunovRate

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

include hcontinuous hadapt hdh hdw hrec hCμ basis in
/-- The white branch of the real-order Lyapunov theorem, for every original
mild solution with a nonzero nonnegative bounded initial class. -/
theorem exists_rate (q : ℝ) (hq : 1 ≤ q) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ⊤ μ →
      0 ≤ᵐ[μ] u₀ → (¬ u₀ =ᵐ[μ] 0) → ∀ (v : Sol u₀) (x : X),
      Tendsto (fun t : ℝ ↦ Real.log (∫ ω, v.value ((t.toNNReal,x),ω)^q ∂ν)/t)
        atTop (𝓝 ℓ) := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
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
    DiffusionInitialState.startsAt_ae μ p trans (dh / dw) dw cH CH hdw' hcH hCH
      (by simpa only [neg_div] using hl) (by simpa only [neg_div] using hu) x (hcontinuous x)
  have hstrong := StrongMarkovStateProperty.finiteStoppingState_of_joint P ℱ B hB hsmp
  obtain ⟨hr,hr'⟩ := SourceWhiteMild.white_range dh dw hdh hdw hrec
  let semigroup := SourceHeatGeneratorIdentification.zeroExtendData μ p s
  obtain ⟨ℓ,hℓ,h⟩ := WhiteLyapunovRate.exists_rate μ k heat semigroup P B hB hp' hlaw'
    ℱ hadapt hstrong hstart β (dh/dw) dw cH CH hdw' hcH hCH hr.le hr' hl' hu' D basis
    dh Cμ cμ hCμ hcμ hlower hupper o q hq
  refine ⟨ℓ,hℓ,?_⟩
  intro u₀ hu₀ hb h₀ hne v x
  apply (h x u₀ hu₀ hb h₀ hne).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hv := WhiteMildChaosCoefficients.field_ae μ k (heat).measurable (heat).nonneg (heat).mass (heat).symmetric
    (heat).chapman (dh/dw) CH (fun t ht x ↦ FundamentalWhiteNorm.uniform_upper k (dh/dw) dw cH CH
      hcH hCH hu' t ht x x) hr' hCH.le β u₀ hu₀ hb D basis v t.toNNReal ht' x
  have he := integral_congr_ae (hv.mono (fun ω hω ↦ congrArg (· ^ q) hω))
  rw [Real.coe_toNNReal t ht.le] at he
  rw [he]
end BCCK.SourceWhiteLyapunovRate
