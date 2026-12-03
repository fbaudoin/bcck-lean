module
public import BCCK.SourceWhiteLyapunovRate
public import BCCK.WhiteMomentLowerRate

/-! # Exact quantitative lower bound for every original white Lyapunov rate -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceWhiteMomentLower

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
  (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw) (hCμ : 0 < Cμ)
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "k" => PositiveTimeHeat.zeroExtend p
local notation "trans" => SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
local notation "heat" => SourceWhiteMild.kernel_properties μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s trans
local notation "Σμ" => AhlforsMeasure.sigmaFinite o dh Cμ hupper
local notation "SC" => AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
set_option quotPrecheck false in
local notation "Sol" => fun β u₀ ↦
  letI : SigmaFinite μ := Σμ
  letI : SecondCountableTopology X := SC
  WhiteMildCompetitor.Solution μ k (heat).measurable D basis u₀ β

include hcontinuous hadapt hdh hdw hrec hCμ basis in
/-- The white branch of the source lower Lyapunov bound, with one structural
constant for every positive coupling and every real order greater than one. -/
theorem lower :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β > 0, ∀ q > 1, ∃ ℓ : ℝ,
      κ*q*(β^2*(q-1))^(dw/(dw-dh)) ≤ ℓ ∧
      ∀ (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ⊤ μ → 0 ≤ᵐ[μ] u₀ →
        (¬ u₀ =ᵐ[μ] 0) → ∀ (v : Sol β u₀) (x : X),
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
  have hdim : dw*(dh/dw)=dh := by field_simp
  have hAdm := SourceWhiteMild.white_admissible dh dw hdh hdw hrec
  obtain ⟨κ,hκ,hLower⟩ := WhiteMomentLowerRate.lower μ k heat semigroup P B hB hp' hlaw'
    ℱ hadapt hstrong hcontinuous hstart (dh/dw) dw cH CH hdw' hcH hCH hr.le hr' hl' hu'
    dh cμ Cμ hcμ hCμ hdim hlower hupper D basis hAdm
  refine ⟨κ,hκ,?_⟩
  intro β hβ q hq
  obtain ⟨ℓ,_,hRate⟩ := SourceWhiteLyapunovRate.exists_rate μ o dh dw cμ Cμ hcμ hlower
    hupper p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec
    β hCμ D basis q hq.le
  let one : X → ℝ := fun _ ↦ 1
  have h₁ : Measurable one := measurable_const
  have hb₁ : MemLp one ⊤ μ :=
    memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le))
  have hn₁ : 0 ≤ᵐ[μ] one := ae_of_all μ (fun _ ↦ zero_le_one)
  have hμ : μ ≠ 0 := by
    intro hzero
    have h := hlower o 1 zero_lt_one
    simp only [hzero,zero_apply,Real.one_rpow,mul_one] at h
    exact (ENNReal.ofReal_pos.mpr hcμ).not_ge h
  let : (ae μ).NeBot := ae_neBot.mpr hμ
  have hne : ¬ one =ᵐ[μ] 0 := by
    intro hh
    obtain ⟨_,h⟩ := hh.exists
    exact one_ne_zero h
  let v : Sol β one :=
    SourceWhiteMild.solution μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu
      s trans hdh hdw hrec β one h₁ hb₁ D basis
  exact ⟨ℓ,hLower β hβ v q hq o ℓ (hRate one h₁ hb₁ hn₁ hne v o),hRate⟩
end BCCK.SourceWhiteMomentLower
