module

public import BCCK.GivenWickAverage
public import PAM.WienerExponentialSeries

/-! # Actual Wick exponential expansion for the original isonormal map -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.GivenWickSeries
open PAM.OrderedWienerTensor

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "T" => TemporalNoise.Space H
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "e" => LinearIsometryEquiv.symm (GivenHilbertWienerFirst.temporalEquivalence D basis)
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)

def term (v : T) (n : ℕ) : Lp ℝ 2 P :=
  (n.factorial : ℝ)⁻¹ • HilbertWienerTransport.integral D basis n
    (PAM.WienerDiagonalTensor.diagonal T n v)

theorem term_eq (v : T) (n : ℕ) :
    term D basis v n = PAM.WienerExponentialSeries.term G N (e v) n := by
  change (n.factorial : ℝ)⁻¹ •
    PAM.OrderedWienerFull.integral G N n (HilbertWienerTransport.kernelEquivalence D basis n
      (PAM.WienerDiagonalTensor.diagonal T n v)) = _
  rw [PAM.WienerExponentialSeries.term]
  congr 2
  exact HilbertTensorTransport.symmetricEquivalence_sym e (fun _ : Fin n ↦ v)

theorem value_eq (v : T) :
    PAM.WienerExponentialPairing.value G N (e v) = W v := by
  apply Lp.ext
  filter_upwards [PAM.WienerExponentialPairing.value_ae G N (e v),
    PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) v] with ω hQ hW
  rw [hQ, hW, PAM.WienerWickExponential.exponential, PAM.GaussianWickExponential.hilbert,
    PAM.GaussianWickExponential.hilbert, GivenHilbertWienerFirst.integral_symm_eq,
    LinearIsometryEquiv.norm_map]

theorem hasSum_term (v : T) : HasSum (term D basis v) (W v) := by
  rw [show term D basis v = PAM.WienerExponentialSeries.term G N (e v) from
    funext (term_eq D basis v)]
  simpa only [value_eq D basis v] using
    PAM.WienerExponentialSeries.hasSum_term G N (e v)

theorem norm_term_sq (v : T) (n : ℕ) :
    ‖term D basis v n‖ ^ 2 = (‖v‖ ^ 2) ^ n / n.factorial := by
  rw [term_eq, PAM.WienerExponentialSeries.norm_term_sq, LinearIsometryEquiv.norm_map]

end BCCK.GivenWickSeries
