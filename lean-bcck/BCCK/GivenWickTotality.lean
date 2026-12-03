module
public import BCCK.GivenGaussianCoordinateWick
/-! # Genuine totality of original given-noise Wick exponentials

The closed span of the ORIGINAL compensated exponential classes is exactly the
original all-W L² subspace. This derives totality from pinned actual exponential
cylinder totality and the proved original first-integral equivalence. Unrelated
ambient randomness is not included, and no Gaussian completeness is postulated.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GivenWickTotality
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise

/-- The actual closed span of all ORIGINAL given-noise Wick classes. -/
def space : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (range W)).topologicalClosure

omit [CompleteSpace H] [P.IsComplete] in
/-- Each original Wick class belongs to its genuine closed span. -/
theorem value_mem (v : TemporalNoise.Space H) : W v ∈ space D :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self v))

omit [CompleteSpace H] in
include basis in
/-- No unrelated original ambient randomness lies in the Wick closed span. -/
theorem space_le_source : space D ≤ FiniteWienerPolynomials.NoiseL2 D := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    rw [← GivenGaussianCoordinateWick.pullback_value D basis v]
    exact GivenGaussianCoordinateRealization.pullback_mem D basis _
  · exact isClosed_aestronglyMeasurable (GivenNoiseSigma.sourceSigma_le D)

include basis in
/-- Actual exponential-cylinder totality gives ALL original noise L². -/
theorem space_eq_source : space D = FiniteWienerPolynomials.NoiseL2 D := by
  apply le_antisymm (space_le_source D basis)
  change lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P ≤ _
  rw [GivenNoiseSigma.noiseLpMeas_eq D basis]
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [← PAM.ExponentialCylinderTotality.space_eq_lpMeas
    (PAM.WienerChaosCompleteness.coordinates N)
    (fun p ↦ D.indexedNoise.measurable p.1 p.2)
    (PAM.WienerChaosCompleteness.memLp_exponential_form G N)]
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨S,a⟩,rfl⟩
    obtain ⟨h,hh⟩ := PAM.WienerChaosCompleteness.exists_exponential_wick G N S a
    let v := GivenHilbertWienerFirst.temporalEquivalence D basis h
    have hw : PAM.WienerExponentialPairing.value G N h = W v := by
      have he := GivenWickSeries.value_eq D basis v
      simpa only [v,LinearIsometryEquiv.symm_apply_apply] using he
    have he : PAM.ExponentialCylinderTotality.exponential
        (PAM.WienerChaosCompleteness.coordinates N)
        (PAM.WienerChaosCompleteness.memLp_exponential_form G N) S a =
        Real.exp (‖h‖ ^ 2 / 2) • PAM.WienerExponentialPairing.value G N h := by
      apply Lp.ext
      filter_upwards [PAM.ExponentialCylinderTotality.exponential_ae_eq
        (PAM.WienerChaosCompleteness.coordinates N)
        (PAM.WienerChaosCompleteness.memLp_exponential_form G N) S a, hh,
        Lp.coeFn_smul (Real.exp (‖h‖ ^ 2 / 2)) (PAM.WienerExponentialPairing.value G N h),
        PAM.WienerExponentialPairing.value_ae G N h] with ω he hh hs hv
      rw [he,hh,hs]
      simp only [Pi.smul_apply,smul_eq_mul,hv]
    change PAM.ExponentialCylinderTotality.exponential
      (PAM.WienerChaosCompleteness.coordinates N)
      (PAM.WienerChaosCompleteness.memLp_exponential_form G N) S a ∈ space D
    rw [he,hw]
    exact (space D).smul_mem _ (value_mem D v)
  · exact Submodule.isClosed_topologicalClosure _
include basis in
/-- Agreement on genuine Wick tests determines continuous operators on original noise L². -/
theorem eq_on_source (L M : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P)
    (he : ∀ v : TemporalNoise.Space H, L (W v) = M (W v))
    (F : FiniteWienerPolynomials.NoiseL2 D) : L F.val = M F.val := by
  have hs : space D ≤ L.eqLocus M := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨v,rfl⟩
      exact he v
    · exact L.isClosed_eqLocus M
  apply hs
  rw [space_eq_source D basis]
  exact F.property
end BCCK.GivenWickTotality
