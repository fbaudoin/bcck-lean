module
public import BCCK.ColoredTermLinearity
public import BCCK.WhiteScalarTerms

/-! Subtraction of actual same-noise scalar cutoff terms. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.RestartTargetSubtraction

variable {Y H Ω : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (ν : Measure Y) (J : Lp H 2 (PAM.HilbertStepEnergy.timeMeasure.prod P) →ₗᵢ[ℝ] Lp ℝ 2 ν)
  (v w z : GivenChronologicalCreation.Target D)

local notation "I" => GivenChronologicalCreation.integral D basis

/-- A literal physical difference gives the actual original Itô difference. -/
theorem integral_sub
    (he : (fun q ↦ (J v.val) q - (J w.val) q) =ᵐ[ν] J z.val) :
    (fun ω ↦ I v ω - I w ω) =ᵐ[P] I z := by
  have h : v - w = z := by
    apply Subtype.ext
    apply J.injective
    change J (v.val-w.val) = J z.val
    rw [map_sub]
    exact Lp.ext ((Lp.coeFn_sub (J v.val) (J w.val)).trans he)
  have hI := congrArg I h
  rw [map_sub] at hI
  exact (Lp.coeFn_sub (I v) (I w)).symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 P ↦ (f : Ω → ℝ)) hI))

end BCCK.RestartTargetSubtraction

namespace BCCK.RestartScalarSubtraction

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]

section White
variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (v w z : WhiteScalarTerms.Term μ D)

theorem white_sub (hv : v.horizon = z.horizon) (hw : w.horizon = z.horizon)
    (he : ∀ q, v.field q - w.field q = z.field q) :
    (fun ω ↦ WhiteScalarTerms.value basis v ω - WhiteScalarTerms.value basis w ω) =ᵐ[P]
      WhiteScalarTerms.value basis z := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let J := (NestedL2Equivalence.equivalence (PAM.HilbertStepEnergy.timeMeasure.prod P) μ).toLinearIsometry
  let T := WhiteScalarTerms.target (D := D) basis
  have h : (fun q ↦ (J (T v).val) q - (J (T w).val) q) =ᵐ[(PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ]
      J (T z).val := by
    filter_upwards [WhiteScalarTerms.target_ae basis v,WhiteScalarTerms.target_ae basis w,
      WhiteScalarTerms.target_ae basis z] with q h₁ h₂ h₃
    change J (T v).val q = WhiteScalarTerms.physical v q at h₁
    change J (T w).val q = WhiteScalarTerms.physical w q at h₂
    change J (T z).val q = WhiteScalarTerms.physical z q at h₃
    rw [h₁,h₂,h₃]
    simp only [WhiteScalarTerms.physical,WhiteScalarProduct.physical,WhiteScalarProduct.cutoff,hv,hw]
    split
    · exact he _
    · exact sub_zero _
  exact ((WhiteScalarTerms.value_ae basis v).sub (WhiteScalarTerms.value_ae basis w)).symm.trans
    ((RestartTargetSubtraction.integral_sub D basis _ J _ _ _ h).trans (WhiteScalarTerms.value_ae basis z))
end White

section Colored
variable {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (v w z : ColoredScalarTerms.Term μ hK D)

theorem colored_sub (hv : v.horizon = z.horizon) (hw : w.horizon = z.horizon)
    (he : ∀ q, v.field q - w.field q = z.field q) :
    (fun ω ↦ ColoredScalarTerms.value basis v ω - ColoredScalarTerms.value basis w ω) =ᵐ[P]
      ColoredScalarTerms.value basis z := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let ν := PAM.HilbertStepEnergy.timeMeasure.prod P
  let J := HilbertFieldRealization.product ν μ (AdmissibleJointFields.spatial μ hK)
  let T := ColoredScalarTerms.target (D := D) basis
  let phys := ColoredScalarTerms.physical (D := D)
  let ob := ColoredTermLinearity.observed (D := D)
  have hm : MeasurableSet {q | phys v q - phys w q = phys z q} :=
    measurableSet_eq_fun ((ColoredTermLinearity.measurable_physical v).sub
      (ColoredTermLinearity.measurable_physical w)) (ColoredTermLinearity.measurable_physical z)
  have hs : (fun q ↦ phys v q - phys w q) =ᵐ[ν.prod μ] phys z := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [ColoredTermLinearity.admissible_observed v,ColoredTermLinearity.admissible_observed w] with q hV hW
    filter_upwards [AdmissiblePotential.integrable_row_ae μ hK hV,
      AdmissiblePotential.integrable_row_ae μ hK hW] with x hvi hwi
    simp only [phys,ColoredTermLinearity.physical_eq,AdmissiblePotential.potential]
    rw [← integral_sub hvi hwi]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change (K x y).toReal * ob v q y - (K x y).toReal * ob w q y = (K x y).toReal * ob z q y
    rw [← mul_sub]
    apply congrArg ((K x y).toReal * ·)
    simp only [ob,ColoredTermLinearity.observed,hv,hw]
    split
    · exact he _
    · exact sub_zero _
  have h := ((ColoredScalarTerms.target_ae basis v).sub (ColoredScalarTerms.target_ae basis w)).trans
    (hs.trans (ColoredScalarTerms.target_ae basis z).symm)
  exact ((ColoredScalarTerms.value_ae basis v).sub (ColoredScalarTerms.value_ae basis w)).symm.trans
    ((RestartTargetSubtraction.integral_sub D basis _ J _ _ _ h).trans (ColoredScalarTerms.value_ae basis z))
end Colored

end BCCK.RestartScalarSubtraction
