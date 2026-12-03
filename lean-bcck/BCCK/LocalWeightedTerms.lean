module
public import BCCK.ColoredScalarTerms
public import BCCK.WhiteScalarTerms

/-! # Original finite stochastic terms constructed with the local weighted moment estimate -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.LocalWeightedTerms
namespace White
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (G : ℝ × X → ℝ) (hG : Measurable G)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (p M : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ M)
  (hi : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)
  (ha : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)
  (hGmass : Integrable (fun z ↦ G z ^ 2) ((GivenWhiteScalarIntegral.timeMeasure T).prod μ))

/-- The actual local white weighted term derives its membership from the original bounds. -/
def term : WhiteScalarTerms.Term μ D where
  horizon := T
  field := RandomCovarianceEnergy.temporalWeighted G U
  membership := LocalWeightedWhite.membership μ D T G hG U hU p M hp hM hi hb hGmass
  measurable_field := RandomCovarianceEnergy.measurable_temporalWeighted hG hU
  adapted_field := WeightedWhiteBracket.adapted_weighted μ D T G U ha

local notation "V" => WhiteScalarTerms.value basis (term μ D T G hG U hU p M hp hM hi hb ha hGmass)

/-- The literal original white term has genuine absolute moments and the deterministic squared bound. -/
theorem moment_bounds :
    Integrable (fun ω ↦ |V ω| ^ p) P ∧
      (∫ ω, |V ω| ^ p ∂P)^(2/p) ≤ GivenGridBracket.constant p ^ (2/p) * M ^ (2/p) *
        (∫ z, G z ^ 2 ∂(GivenWhiteScalarIntegral.timeMeasure T).prod μ) :=
  ⟨(LocalWeightedWhite.integral_moment μ D basis T G hG U hU p M hp hM hi hb ha hGmass).1,
    LocalWeightedWhite.integral_moment_root μ D basis T G hG U hU p M hp hM hi hb ha hGmass⟩

/-- The actual original scalar terminal value is measurable on the original sample space. -/
theorem measurable_value (e : WhiteScalarTerms.Term μ D) :
    Measurable (WhiteScalarTerms.value basis e) :=
  (((GivenWhiteScalarIntegral.martingale_process μ D basis e.horizon e.field
    e.membership e.measurable_field e.adapted_field).1 e.horizon).measurable).mono
      (D.filtration.le e.horizon) le_rfl

end White

namespace Colored
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (T : ℝ≥0) (G : ℝ × X → ℝ) (hG : Measurable G)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (p M : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ M)
  (hi : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)
  (ha : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)
  (hGmass : AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := K) G < ∞)

/-- The actual local colored weighted term derives both full admissibility and signed-potential L². -/
def term : ColoredScalarTerms.Term μ hK D where
  horizon := T
  field := RandomCovarianceEnergy.temporalWeighted G U
  membership := (LocalWeightedColored.membership μ hK D T G hG U hU p M hp hM hi hb hGmass).2
  measurable_field := RandomCovarianceEnergy.measurable_temporalWeighted hG hU
  admissible_field := (LocalWeightedColored.membership μ hK D T G hG U hU p M hp hM hi hb hGmass).1
  adapted_field := WeightedColoredBracket.adapted_weighted μ hK D T G U ha

local notation "V" => ColoredScalarTerms.value basis
  (term μ hK D T G hG U hU p M hp hM hi hb ha hGmass)

/-- The literal original colored term has genuine absolute moments and its full energy bound. -/
theorem moment_bounds :
    Integrable (fun ω ↦ |V ω| ^ p) P ∧
      (∫ ω, |V ω| ^ p ∂P)^(2/p) ≤ GivenGridBracket.constant p ^ (2/p) * M ^ (2/p) *
        (AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := K) G).toReal :=
  ⟨(LocalWeightedColored.integral_moment μ hK D basis T G hG U hU p M hp hM hi hb ha hGmass).1,
    LocalWeightedColored.integral_moment_root μ hK D basis T G hG U hU p M hp hM hi hb ha hGmass⟩

/-- The actual original scalar terminal value is measurable on the original sample space. -/
theorem measurable_value (e : ColoredScalarTerms.Term μ hK D) :
    Measurable (ColoredScalarTerms.value basis e) :=
  (((GivenScalarIntegral.martingale_process μ hK D basis e.horizon e.field
    e.membership e.measurable_field e.admissible_field e.adapted_field).1 e.horizon).measurable).mono
      (D.filtration.le e.horizon) le_rfl

end Colored
end BCCK.LocalWeightedTerms
