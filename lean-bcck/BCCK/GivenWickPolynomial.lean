module
public import BCCK.GivenWickSeries
public import PAM.WienerWickCoefficient

/-! # Actual original isonormal diagonal chaoses have their scalar Wick polynomial representatives -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.GivenWickPolynomial

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Every normalized original diagonal coefficient is its literal scalar Wick polynomial. -/
theorem term_ae (v : TemporalNoise.Space H) (n : ℕ) :
    (GivenWickSeries.term D basis v n : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ PAM.WickPolynomial.coefficient (D.W v ω) (‖v‖^2) n) := by
  let G := HilbertNoisePresentation.unitMass (H := H)
  let N := D.indexedNoise
  let e := (GivenHilbertWienerFirst.temporalEquivalence D basis).symm
  rw [GivenWickSeries.term_eq]
  have h := PAM.WienerWickCoefficient.integral_ae_polynomial G N (e v) n
  have hnoise := D.noise_ae v
  filter_upwards [h,hnoise] with ω h hw
  rw [h,PAM.WienerWickCoefficient.polynomial,GivenHilbertWienerFirst.integral_symm_eq,
    LinearIsometryEquiv.norm_map]
  exact congrArg (fun a ↦ PAM.WickPolynomial.coefficient a (‖v‖^2) n) hw

end BCCK.GivenWickPolynomial
