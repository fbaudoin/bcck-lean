module

public import BCCK.WhiteWickPos
public import BCCK.SourceWhiteMild
public import BCCK.SourceHeatGeneratorIdentification
public import BCCK.SourceStrongMarkovData
public import BCCK.DiffusionInitialState

/-! # Positive-time positivity from the original source white heat and process assumptions -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.SourceWhiteMildPositivity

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
  (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (hcontinuous : ∀ᵐ ω ∂P x, Continuous (fun t ↦ B t ω))

local notation "q" => PositiveTimeHeat.zeroExtend p
local notation "trans" => SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
local notation "U" => SourceWhiteMild.solution μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
  hl hu s trans hdh hdw hrec β u₀ h₀ hb D basis

set_option maxHeartbeats 900000 in
include hadapt h₀n hT hcontinuous in
theorem ae_nonneg_and_pos :
    (0 ≤ᵐ[ν] fun ω ↦ (U).value ((T,x),ω)) ∧
      ((¬ u₀ =ᵐ[μ] 0) → ∀ᵐ ω ∂ν, 0 < (U).value ((T,x),ω)) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ hupper
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
  have k := SourceWhiteMild.kernel_properties μ o dh dw cμ Cμ hcμ hlower hupper p hp
    cH CH hcH hCH hl hu s trans
  have hpq : ContinuousOn (fun a : ℝ × (X × X) ↦ q a.1 a.2.1 a.2.2) {a | 0 < a.1} :=
    hp.congr (fun a ha ↦ PositiveTimeHeat.zeroExtend_of_pos p ha _ _)
  have hlawq (t : ℝ≥0) (ht : 0 < t) (y : X) (E : Set X) (hE : MeasurableSet E) :
      (P y).real (B t ⁻¹' E) = ∫ z in E, q t y z ∂μ := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (NNReal.coe_pos.mpr ht)] using hlaw t ht y E hE
  have huq (t : ℝ) (ht : 0 < t) (y z : X) : q t y z ≤ CH * t ^ (-(dh / dw)) := by
    rw [PositiveTimeHeat.zeroExtend_of_pos p ht]
    exact SubGaussianKernelBounds.uniform_upper p (dh / dw) dw cH CH hcH.le hCH.le
      (by simpa only [neg_div] using hu) t ht y z
  have hpos (t : ℝ) (ht : 0 < t) (y z : X) : 0 < q t y z := by
    rw [PositiveTimeHeat.zeroExtend_of_pos p ht]
    exact (mul_pos (mul_pos hcH (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)).trans_le (hl t ht y z)
  have hstart : ∀ᵐ ω ∂P x, B 0 ω = x :=
    DiffusionInitialState.startsAt_ae μ p trans (dh / dw) dw cH CH
      (lt_of_lt_of_le one_lt_two hdw) hcH hCH
      (by simpa only [neg_div] using hl) (by simpa only [neg_div] using hu) x hcontinuous
  have hstrong := StrongMarkovStateProperty.finiteStoppingState_of_joint P ℱ B hB hsmp
  have hr := (SourceWhiteMild.white_range dh dw hdh hdw hrec).2
  let semigroup := SourceHeatGeneratorIdentification.zeroExtendData μ p s
  let hv : WhiteMildCompetitor.Solution μ q k.measurable D basis u₀ β := U
  change (0 ≤ᵐ[ν] fun ω ↦ hv.value ((T,x),ω)) ∧
    ((¬ u₀ =ᵐ[μ] 0) → ∀ᵐ ω ∂ν, 0 < hv.value ((T,x),ω))
  refine ⟨WhiteWickNonneg.solution_ae_nonneg μ q k semigroup P B hB hpq hlawq ℱ hadapt hstrong
    (dh / dw) CH huq hr hCH.le β u₀ h₀ hb h₀n D basis T hT x hstart hv, ?_⟩
  intro hne
  exact WhiteWickPos.solution_ae_pos μ q k semigroup P B hB hpq hlawq ℱ hadapt hstrong
    (dh / dw) CH huq hr hCH.le β u₀ h₀ hb h₀n D basis T hT x hstart hpos hne hv

end BCCK.SourceWhiteMildPositivity
