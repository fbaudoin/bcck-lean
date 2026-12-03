module
public import BCCK.AdaptedSkorohod
public import BCCK.GivenScalarIntegral
public import BCCK.GivenWhiteScalarIntegral

/-! # Original finite scalar-field integrals are literal-cylinder divergences

The colored branch retains the full spatial covariance-null class and the WEAK
local signed-potential product L² criterion. The white branch retains literal
physical product L². Their actual original local fields determine the genuine
random temporal-Hilbert class. Scalar adaptation derives the required coarse
Hilbert adaptation; no Hilbert predictability, future energy or every-time
sample L² premise is supplied. The ACTUAL constructed scalar process equals
the unique cylinder-defined divergence of that SAME original temporal class.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ScalarSkorohod
open FiniteWienerPolynomials

namespace Colored
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ)
  (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2
    (((GivenScalarIntegral.timeMeasure T).prod P).prod μ))

/-- The ORIGINAL full-covariance scalar field determines its actual finite temporal class. -/
def temporal : Lp (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)) 2 P :=
  AdaptedSkorohod.finiteTemporal D (GivenScalarIntegral.raw μ hK D T Φ hphysical) T
    (GivenScalarIntegral.memLp_raw μ hK D T Φ hphysical)

omit [P.IsComplete] in
/-- Inverse temporal reading gives exactly the original local covariance-completion field. -/
theorem inverse_ae :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    (OriginalTemporalFubini.equivalence (H := AdmissibleJointFields.Hilbert μ hK) P).symm
      (temporal μ hK D T Φ hphysical) =ᵐ[PAM.HilbertStepEnergy.timeMeasure.prod P]
      ((Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator
        (fun q ↦ GivenScalarIntegral.field μ hK D T Φ hphysical ((q.1 : ℝ),q.2))) :=
  AdaptedSkorohod.finite_inverse_ae D (GivenScalarIntegral.raw μ hK D T Φ hphysical) T
    (GivenScalarIntegral.memLp_raw μ hK D T Φ hphysical)

variable
  (hΦ : Measurable Φ)
  (hadm : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
    AdmissibleTests.Admissible μ K (fun x ↦ Φ (q,x)))
  (ha : ∀ᵐ r ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[D.filtration r.toNNReal] (fun sample ↦ Φ ((r,sample),x)) P)

omit [P.IsComplete] in
include hadm in
/-- The SAME field read by temporal Fubini realizes the literal original full scalar tests. -/
theorem realizes : AdmissibleJointCorrespondence.Realizes
    ((GivenScalarIntegral.timeMeasure T).prod P) μ hK Φ
      (GivenScalarIntegral.field μ hK D T Φ hphysical) :=
  GivenScalarIntegral.field_sections μ hK D T Φ hphysical hadm

/-- Literal original scalar adaptation and WEAK local energy derive the actual Skorohod value. -/
theorem exists_value : ∃ Z : NoiseL2 D,
    CylinderSkorohod.Tests D (temporal μ hK D T Φ hphysical) Z ∧
      Z.val =ᵐ[P] GivenScalarIntegral.process μ hK D basis T Φ hphysical hΦ hadm ha T :=
  AdaptedSkorohod.finite_exists_value D basis
    (GivenScalarIntegral.raw μ hK D T Φ hphysical)
    (GivenScalarIntegral.stronglyMeasurable_raw μ hK D T Φ hphysical) T
    (GivenScalarIntegral.adapted_raw μ hK D T Φ hphysical hΦ hadm ha)
    (GivenScalarIntegral.memLp_raw μ hK D T Φ hphysical)

/-- Every literal-cylinder divergence of the original scalar field is its ACTUAL scalar process. -/
theorem value_ae (Z : NoiseL2 D)
    (ht : CylinderSkorohod.Tests D (temporal μ hK D T Φ hphysical) Z) :
    Z.val =ᵐ[P] GivenScalarIntegral.process μ hK D basis T Φ hphysical hΦ hadm ha T := by
  obtain ⟨Z',hZ',he⟩ := exists_value μ hK D basis T Φ hphysical hΦ hadm ha
  rw [CylinderSkorohod.unique_value D basis _ Z Z' ht hZ']
  exact he

include hΦ hadm ha in
/-- Actual adjoint membership for the ORIGINAL finite scalar covariance-class integrand. -/
theorem mem_domain : temporal μ hK D T Φ hphysical ∈
    (GaussianDivergence.divergence D basis).domain := by
  obtain ⟨Z,hZ,_⟩ := exists_value μ hK D basis T Φ hphysical hΦ hadm ha
  exact (CylinderSkorohod.domain_iff_exists_tests D basis _).mpr ⟨Z,hZ⟩
/-- The ACTUAL adjoint value of the original scalar temporal class is its actual scalar process. -/
theorem divergence_ae :
    (GaussianDivergence.divergence D basis
      ⟨temporal μ hK D T Φ hphysical, mem_domain μ hK D basis T Φ hphysical hΦ hadm ha⟩).val
        =ᵐ[P] GivenScalarIntegral.process μ hK D basis T Φ hphysical hΦ hadm ha T := by
  apply value_ae μ hK D basis T Φ hphysical hΦ hadm ha
  exact (CylinderSkorohod.graph_iff_tests D basis _ _).mp
    ⟨mem_domain μ hK D basis T Φ hphysical hΦ hadm ha,rfl⟩
end Colored

namespace White
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ)
  (hLp : MemLp Φ 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ))

/-- The ORIGINAL physical white scalar L² field determines its actual finite temporal class. -/
def temporal : Lp (TemporalNoise.Space (Lp ℝ 2 μ)) 2 P :=
  AdaptedSkorohod.finiteTemporal D (GivenWhiteScalarIntegral.raw μ D T Φ hLp) T
    (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hLp)

omit [P.IsComplete] in
/-- Genuine inverse temporal reading gives exactly the original white spatial L² field. -/
theorem inverse_ae :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    (OriginalTemporalFubini.equivalence (H := Lp ℝ 2 μ) P).symm
      (temporal μ D T Φ hLp) =ᵐ[PAM.HilbertStepEnergy.timeMeasure.prod P]
      ((Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator
        (fun q ↦ GivenWhiteScalarIntegral.field μ D T Φ hLp ((q.1 : ℝ),q.2))) :=
  AdaptedSkorohod.finite_inverse_ae D (GivenWhiteScalarIntegral.raw μ D T Φ hLp) T
    (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hLp)

omit [P.IsComplete] in
/-- The same temporal white field has the literal original physical scalar sections. -/
theorem sections : ∀ᵐ q ∂(GivenWhiteScalarIntegral.timeMeasure T).prod P,
    (fun x ↦ Φ (q,x)) =ᵐ[μ] (GivenWhiteScalarIntegral.field μ D T Φ hLp q : X → ℝ) :=
  GivenWhiteScalarIntegral.field_sections μ D T Φ hLp

variable (hΦ : Measurable Φ)
  (ha : ∀ᵐ r ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[D.filtration r.toNNReal] (fun sample ↦ Φ ((r,sample),x)) P)

/-- Original scalar adaptation and local physical L² derive the actual white Skorohod value. -/
theorem exists_value : ∃ Z : NoiseL2 D,
    CylinderSkorohod.Tests D (temporal μ D T Φ hLp) Z ∧
      Z.val =ᵐ[P] GivenWhiteScalarIntegral.process μ D basis T Φ hLp hΦ ha T :=
  AdaptedSkorohod.finite_exists_value D basis
    (GivenWhiteScalarIntegral.raw μ D T Φ hLp)
    (GivenWhiteScalarIntegral.stronglyMeasurable_raw μ D T Φ hLp) T
    (GivenWhiteScalarIntegral.adapted_raw μ D T Φ hLp hΦ ha)
    (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hLp)

/-- Every literal-cylinder divergence of the original white scalar field is its ACTUAL process. -/
theorem value_ae (Z : NoiseL2 D)
    (ht : CylinderSkorohod.Tests D (temporal μ D T Φ hLp) Z) :
    Z.val =ᵐ[P] GivenWhiteScalarIntegral.process μ D basis T Φ hLp hΦ ha T := by
  obtain ⟨Z',hZ',he⟩ := exists_value μ D basis T Φ hLp hΦ ha
  rw [CylinderSkorohod.unique_value D basis _ Z Z' ht hZ']
  exact he

include hΦ ha in
/-- Actual adjoint membership for the ORIGINAL finite white scalar integrand. -/
theorem mem_domain : temporal μ D T Φ hLp ∈
    (GaussianDivergence.divergence D basis).domain := by
  obtain ⟨Z,hZ,_⟩ := exists_value μ D basis T Φ hLp hΦ ha
  exact (CylinderSkorohod.domain_iff_exists_tests D basis _).mpr ⟨Z,hZ⟩
/-- The ACTUAL adjoint value of the original white temporal class is its actual scalar process. -/
theorem divergence_ae :
    (GaussianDivergence.divergence D basis
      ⟨temporal μ D T Φ hLp, mem_domain μ D basis T Φ hLp hΦ ha⟩).val
        =ᵐ[P] GivenWhiteScalarIntegral.process μ D basis T Φ hLp hΦ ha T := by
  apply value_ae μ D basis T Φ hLp hΦ ha
  exact (CylinderSkorohod.graph_iff_tests D basis _ _).mp
    ⟨mem_domain μ D basis T Φ hLp hΦ ha,rfl⟩
end White
end BCCK.ScalarSkorohod
