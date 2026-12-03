module
public import BCCK.GivenWickAverage

/-! # Pairing a genuine original Wick path average with a fixed original test -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.GivenWickAveragePairing

variable {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} (D : IsonormalData.Data H Ω P)
  (ν : Measure A) [IsFiniteMeasure ν] (v : A → TemporalNoise.Space H)
  (f : A → ℝ)

local notation "Z" => PAM.GaussianWickExponential.hilbert D.isometry
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)

/-- Exact pairing with a fixed original compensated test, including signed weights and pairings. -/
theorem integral_eq (hv : StronglyMeasurable v)
    (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (hf : MemLp f ∞ ν) (h : TemporalNoise.Space H) :
    (∫ ω, GivenWickAverage.average D ν v f ω * Z h ω ∂P) =
      ∫ a, f a * Real.exp (inner ℝ h (v a)) ∂ν := by
  have hi := GivenWickAverage.integrable_weighted D ν v f hv R hR hf
  let L := innerSL ℝ (W h)
  have houter : (∫ ω, GivenWickAverage.average D ν v f ω * Z h ω ∂P) =
      L (GivenWickAverage.average D ν v f) := by
    change _ = inner ℝ (W h) (GivenWickAverage.average D ν v f)
    rw [PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) h] with ω hω
    rw [hω,mul_comm]
  rw [houter]
  change L (∫ a, f a • W (v a) ∂ν) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with a
  have hh : inner ℝ (W h) (W (v a)) = Real.exp (inner ℝ h (v a)) := by
    rw [PAM.L2Pairing.inner_eq_integral_mul,← PAM.GaussianWickExponential.integral_hilbert_mul
      D.isometry (GivenWickAverage.law D)]
    apply integral_congr_ae
    filter_upwards [PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) h,
      PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) (v a)] with ω h₁ h₂
    rw [h₁,h₂]
  change inner ℝ (W h) (f a • W (v a)) = _
  rw [real_inner_smul_right,hh]
end BCCK.GivenWickAveragePairing
