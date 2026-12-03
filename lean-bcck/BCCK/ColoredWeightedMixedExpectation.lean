module
public import BCCK.WeightedColoredBracket
public import BCCK.ColoredScalarTermProcess

/-! # The signed ordinary covariance integral with sample expectation inside -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredWeightedMixedExpectation

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K))
  {P : Measure Ω} (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  (T : ℝ≥0) (G : ℝ × X → ℝ) (hG : Measurable G)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (B : ℝ) (hi : ∀ s y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ (2 : ℝ)) P)
  (hb : ∀ s y, (∫ ω, |U ((s,ω),y)| ^ (2 : ℝ) ∂P) ≤ B)

local notation "ν" => GivenScalarIntegral.timeMeasure T
local notation "ρ" => (ν).prod (μ.prod μ)
local notation "Φ" => RandomCovarianceEnergy.temporalWeighted G U

include hK hG hU hi hb D in
/-- The original signed bracket expectation is exactly its ordinary time-spatial integral of mixed expectations. -/
theorem bracket_expectation (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ⊤) :
    (∫ ω, OriginalScalarBDG.Colored.bracket (K := K) μ T Φ ω ∂P) =
      ∫ s, ∫ y, ∫ z,
        G (s,y) * G (s,z) * (AdmissibleTests.covariance μ K y z).toReal *
          (∫ ω, U ((s,ω),y) * U ((s,ω),z) ∂P) ∂μ ∂μ ∂ν := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let F := WeightedColoredBracket.signed (K := K) μ G U
  have hI : Integrable F ((ρ).prod P) :=
    WeightedColoredBracket.signed_integrable μ hK D T G hG U hU 2 B le_rfl hi hb hfin
  have hprod : (fun a ↦ ∫ ω, F (a,ω) ∂P) =
      fun a ↦ G (a.1,a.2.1) * G (a.1,a.2.2) *
        (AdmissibleTests.covariance μ K a.2.1 a.2.2).toReal *
          (∫ ω, U ((a.1,ω),a.2.1) * U ((a.1,ω),a.2.2) ∂P) := by
    funext a
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [F, WeightedColoredBracket.signed, CovariancePairing.covarianceIntegrand,
      RandomCovarianceEnergy.temporalWeighted]
    ring
  calc
    _ = ∫ ω, ∫ a, F (a,ω) ∂ρ ∂P :=
      integral_congr_ae (WeightedColoredBracket.bracket_signed_ae μ hK D T G hG U hU
        2 B le_rfl hi hb hfin)
    _ = ∫ a, ∫ ω, F (a,ω) ∂P ∂ρ := (integral_integral_swap (f := fun a ω ↦ F (a,ω)) hI).symm
    _ = _ := by
      rw [integral_prod _ hI.integral_prod_left]
      apply integral_congr_ae
      filter_upwards [hI.integral_prod_left.prod_right_ae] with s hs
      rw [integral_prod _ hs]
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with z
      exact congrFun hprod (s,(y,z))

variable [P.IsComplete] {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))

/-- The second moment of an original terminal term is the expected signed bracket. -/
theorem terminal_second_eq_bracket (e : ColoredScalarTerms.Term μ hK D) :
    (∫ ω, ColoredScalarTerms.value basis e ω ^ 2 ∂P) =
      ∫ ω, OriginalScalarBDG.Colored.bracket (K := K) μ e.horizon e.field ω ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let u := GivenScalarIntegral.raw μ hK D e.horizon e.field e.membership
  have hU₀ := GivenScalarIntegral.memLp_raw μ hK D e.horizon e.field e.membership
  have hiU := (memLp_two_iff_integrable_sq_norm hU₀.aestronglyMeasurable).mp hU₀
  have he := GivenFiniteAdaptedIntegral.process_energy D basis u e.horizon
    (GivenScalarIntegral.stronglyMeasurable_raw μ hK D e.horizon e.field e.membership)
    (GivenScalarIntegral.adapted_raw μ hK D e.horizon e.field e.membership
      e.measurable_field e.admissible_field e.adapted_field) hU₀ e.horizon le_rfl
  change (∫ ω, ColoredScalarTerms.value basis e ω ^ 2 ∂P) = _ at he
  refine he.trans ?_
  change (∫ q : ℝ × Ω, ‖u q.1.toNNReal q.2‖^2 ∂(GivenScalarIntegral.timeMeasure e.horizon).prod P) = _
  have hiU' : Integrable (fun q : ℝ × Ω ↦ ‖u q.1.toNNReal q.2‖^2)
      ((GivenScalarIntegral.timeMeasure e.horizon).prod P) := hiU
  rw [integral_prod _ hiU']
  change (∫ s, ∫ ω, ‖u s.toNNReal ω‖^2 ∂P ∂GivenScalarIntegral.timeMeasure e.horizon) = _
  have hs : (∫ s, ∫ ω, ‖u s.toNNReal ω‖^2 ∂P ∂GivenScalarIntegral.timeMeasure e.horizon) =
      ∫ ω, ∫ s, ‖u s.toNNReal ω‖^2 ∂GivenScalarIntegral.timeMeasure e.horizon ∂P :=
    integral_integral_swap (f := fun (s : ℝ) (ω : Ω) ↦ ‖u s.toNNReal ω‖^2) hiU'
  exact hs.trans (integral_congr_ae (OriginalScalarBDG.Colored.bracket_ae μ hK D e.horizon e.field
    e.membership e.admissible_field))

end BCCK.ColoredWeightedMixedExpectation
