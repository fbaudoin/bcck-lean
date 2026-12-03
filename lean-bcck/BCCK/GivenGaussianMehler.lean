module
public import BCCK.GivenWickTotality
public import BCCK.ScalarChaosProjection
/-! # Genuine Mehler representation for the original given isonormal noise

The actual product copied-average operator is transported through the PROVED
law-backed original-noise coordinate equivalence. Matching actual Wick actions
and their proved original all-W L² totality identify it with the ORIGINAL
spectral chaos damping, on unchanged Ω/P and arbitrary basis index.
No target intertwining, sample-space isomorphism or ambient Gaussian completeness
is assumed. The orthogonal projection used below only extends the transported
operator to ambient L²; the equality is stated on original noise classes.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GivenGaussianMehler
/-- The original damping correlation is an actual admissible mixing parameter. -/
theorem correlation_bound (s : ℝ≥0) : |Real.exp (-(s : ℝ))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.2)
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "E" => GivenGaussianCoordinateRealization.equivalence D basis
local notation "B" => GivenGaussianCoordinateRealization.pullback D basis

/-- Actual coordinate mixing transported on original noise, projected for ambient extension. -/
def transferred (a : ℝ) (ha : |a| ≤ 1) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (B).toContinuousLinearMap.comp ((GaussianProductMix.operator ι a ha).comp
    ((E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ScalarChaosProjection.noiseProjection D)))

omit [CompleteSpace H] in
/-- True copied Wick action gives the matching ORIGINAL Wick action. -/
theorem transferred_value (a : ℝ) (ha : |a| ≤ 1) (v : TemporalNoise.Space H) :
    transferred D basis a ha (W v) = W (a • v) := by
  let F : FiniteWienerPolynomials.NoiseL2 D :=
    ⟨W v, by
      rw [← GivenGaussianCoordinateWick.pullback_value D basis v]
      exact GivenGaussianCoordinateRealization.pullback_mem D basis _⟩
  have hE : (E).symm F = GivenGaussianCoordinateWick.value D basis v := by
    apply (E).injective
    rw [(E).apply_symm_apply]
    apply Subtype.ext
    exact (GivenGaussianCoordinateWick.pullback_value D basis v).symm
  change B (GaussianProductMix.operator ι a ha
    ((E).symm (ScalarChaosProjection.noiseProjection D F.val))) = _
  rw [ScalarChaosProjection.noiseProjection_noise,hE,
    GivenGaussianCoordinateWick.operator_value,GivenGaussianCoordinateWick.pullback_value]

/-- Genuine original Wick totality identifies the FULL operators on all original noise L². -/
theorem transferred_eq_damping (s : ℝ≥0) (F : FiniteWienerPolynomials.NoiseL2 D) :
    transferred D basis (Real.exp (-(s : ℝ)))
      (correlation_bound s) F.val =
      PAM.WienerDamping.damping G N s F.val := by
  apply GivenWickTotality.eq_on_source D basis
  intro v
  rw [transferred_value,GivenGaussianCoordinateWick.damping_value D basis]

/-- The ORIGINAL spectral operator intertwines genuine literal coordinate mixing. -/
theorem damping_pullback (s : ℝ≥0) (f : Lp ℝ 2 (GaussianProductMix.law ι)) :
    PAM.WienerDamping.damping G N s (B f) =
      B (GaussianProductMix.operator ι (Real.exp (-(s : ℝ)))
        (correlation_bound s) f) := by
  have he := transferred_eq_damping D basis s (E f)
  change transferred D basis _ _ (B f) =
    PAM.WienerDamping.damping G N s (B f) at he
  rw [← he]
  change B (GaussianProductMix.operator ι (Real.exp (-(s : ℝ))) (correlation_bound s)
    ((E).symm (ScalarChaosProjection.noiseProjection D (E f).val))) = _
  rw [ScalarChaosProjection.noiseProjection_noise,(E).symm_apply_apply]
end BCCK.GivenGaussianMehler
