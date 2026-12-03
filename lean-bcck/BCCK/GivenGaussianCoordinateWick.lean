module
public import BCCK.GivenGaussianCoordinateFirst
public import BCCK.GivenWickSeries
public import BCCK.GaussianDampingMean
/-! # Genuine copied Wick action and original spectral Wick action

The actual coordinate-space copied-average operator acts on compensated Gaussian
exponentials by scaling the original Hilbert direction. The proof uses the
proved first-space mixing identity and actual Gaussian integrals. Separately,
the original chaos-series damping has the matching Wick action. Full operator
intertwining and strict positivity require the remaining density argument.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GivenGaussianCoordinateWick
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "X" => GivenGaussianCoordinateFirst.first D basis
local notation "V" => PAM.WickCylinderProjection.value X (GivenGaussianCoordinateFirst.law D basis)

/-- The genuine compensated coordinate-space Wick L² class. -/
def value (v : TemporalNoise.Space H) : Lp ℝ 2 (GaussianProductMix.law ι) := V v

/-- Scalar direction scaling retains the literal compensated scalar exponential AE. -/
theorem value_smul_ae (a : ℝ) (v : TemporalNoise.Space H) :
    value D basis (a • v) =ᵐ[GaussianProductMix.law ι]
      PAM.GaussianWickExponential.scalar (X v) (‖v‖ ^ 2).toNNReal a := by
  have hs : X (a • v) =ᵐ[GaussianProductMix.law ι] a • (X v : (ι → ℝ) → ℝ) := by
    rw [map_smul]
    exact Lp.coeFn_smul a (X v)
  filter_upwards [PAM.WickCylinderProjection.value_ae X
    (GivenGaussianCoordinateFirst.law D basis) (a • v), hs] with x hx hs
  rw [show value D basis (a • v) x = PAM.GaussianWickExponential.hilbert X (a • v) x from hx]
  simp only [PAM.GaussianWickExponential.hilbert, PAM.GaussianWickExponential.scalar,
    hs, Pi.smul_apply, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.coe_toNNReal _ (sq_nonneg _)]

/-- Literal coordinate pullback gives the ORIGINAL given-noise Wick class. -/
theorem pullback_value (v : TemporalNoise.Space H) :
    GivenGaussianCoordinateRealization.pullback D basis (value D basis v) =
      PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D) v := by
  apply Lp.ext
  have hv := (GivenGaussianCoordinateRealization.measurePreserving D basis).quasiMeasurePreserving
    |>.ae (PAM.WickCylinderProjection.value_ae X
      (GivenGaussianCoordinateFirst.law D basis) v)
  filter_upwards [GivenGaussianCoordinateRealization.pullback_ae D basis (value D basis v),
    hv, GivenGaussianCoordinateFirst.first_comp_coordinates D basis v,
    PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) v]
    with ω hp hv hf hD
  rw [hp]
  change V v (GivenGaussianCoordinates.coordinates D basis ω) = _
  rw [hv,hD]
  simp only [PAM.GaussianWickExponential.hilbert,hf]

/-- Actual copied Gaussian integration scales the genuine Wick direction. -/
theorem operator_value (a : ℝ) (ha : |a| ≤ 1) (v : TemporalNoise.Space H) :
    GaussianProductMix.operator ι a ha (value D basis v) = value D basis (a • v) := by
  have hv := (GaussianProductMix.measurePreserving_mix ι a ha).quasiMeasurePreserving.ae
    (PAM.WickCylinderProjection.value_ae X (GivenGaussianCoordinateFirst.law D basis) v)
  have hprod : (fun q ↦ value D basis v (GaussianProductMix.mix a q))
      =ᵐ[(GaussianProductMix.law ι).prod (GaussianProductMix.law ι)]
      (fun q ↦ PAM.GaussianWickExponential.scalar (X v) (‖v‖ ^ 2).toNNReal a q.1 *
        PAM.GaussianWickExponential.scalar (X v) (‖v‖ ^ 2).toNNReal
          (Real.sqrt (1-a^2)) q.2) := by
    filter_upwards [hv,GivenGaussianCoordinateFirst.first_mix D basis a ha v]
      with q hv hm
    change V v (GaussianProductMix.mix a q) = _
    rw [hv,PAM.GaussianWickExponential.hilbert_eq_scalar]
    simp only [PAM.GaussianWickExponential.scalar,hm,one_mul,one_pow]
    have he := PAM.GaussianWickExponential.scalar_mehler_factor a ha
      (‖v‖ ^ 2).toNNReal 1 (X v q.1) (X v q.2)
    simpa only [PAM.GaussianWickExponential.scalar,id_eq,one_mul,one_pow,mul_one] using he
  apply Lp.ext
  filter_upwards [GaussianProductMix.operator_ae_eq ι a ha (value D basis v),
    Measure.ae_ae_of_ae_prod hprod,value_smul_ae D basis a v] with x hx hp ht
  rw [hx,integral_congr_ae hp,integral_const_mul,
    PAM.GaussianWickExponential.integral_scalar (GivenGaussianCoordinateFirst.law D basis v),
    mul_one,ht]
variable [CompleteSpace H]
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise

include basis in
/-- Actual original spectral damping has the matching Wick action, proved by its series. -/
theorem damping_value (s : ℝ≥0) (v : TemporalNoise.Space H) :
    PAM.WienerDamping.damping G N s
      (PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D) v) =
      PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)
        (Real.exp (-(s : ℝ)) • v) := by
  have hs := (PAM.WienerDamping.damping G N s).hasSum (GivenWickSeries.hasSum_term D basis v)
  have ht (n : ℕ) : PAM.WienerDamping.damping G N s (GivenWickSeries.term D basis v n) =
      GivenWickSeries.term D basis (Real.exp (-(s : ℝ)) • v) n := by
    rw [GivenWickSeries.term_eq,GivenWickSeries.term_eq,map_smul,
      PAM.WienerExponentialSeries.term_smul]
    rw [PAM.WienerExponentialSeries.term,map_smul,PAM.WienerDamping.damping_integral]
    rw [smul_comm]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [ht] at hs
  exact hs.unique (GivenWickSeries.hasSum_term D basis (Real.exp (-(s : ℝ)) • v))
end BCCK.GivenGaussianCoordinateWick
