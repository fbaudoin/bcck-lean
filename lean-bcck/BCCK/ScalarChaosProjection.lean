module
public import BCCK.GaussianChaosCoefficients
public import BCCK.WienerDivergenceDomain
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Actual contractive scalar chaos projections on the original ambient L²

Project onto the genuine original-noise L² subspace, extract the actual nth
kernel, and realize its SAME original multiple integral. Actual factorial
energy proves contractivity, rather than an assumed coefficient norm formula.
The projections retain each genuine grade and recover every original-noise
random variable. An arbitrary ambient variable is projected onto the noise
information; ambient-noise completeness is never assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped DirectSum Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ScalarChaosProjection
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- The actual Hilbert projection onto the original all-W scalar L² information. -/
def noiseProjection : Lp ℝ 2 P →L[ℝ] NoiseL2 D :=
  (NoiseL2 D).orthogonalProjectionOnto

omit [CompleteSpace H] [P.IsComplete] in
/-- Original-noise scalar classes are retained exactly by their actual Hilbert projection. -/
theorem noiseProjection_noise (F : NoiseL2 D) : noiseProjection D F.val = F :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self F

/-- The actual original nth coefficient realized back in the SAME original noise L². -/
def noiseGrade (n : ℕ) : NoiseL2 D →L[ℝ] NoiseL2 D :=
  (gradeIntegral D basis n).comp (GaussianChaosCoefficients.coefficient D basis n)

/-- The true n!-weighted original energy makes every realized grade contractive. -/
theorem norm_noiseGrade_le (n : ℕ) (F : NoiseL2 D) :
    ‖noiseGrade D basis n F‖ ≤ ‖F‖ := by
  have he := HilbertWienerTransport.hasSum_energy D basis
    (fun j ↦ GaussianChaosCoefficients.coefficient D basis j F) F.val
    (GaussianChaosCoefficients.hasSum_coefficients D basis F)
  have hn := he.summable.le_tsum n (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [he.tsum_eq] at hn
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖HilbertWienerTransport.integral D basis n
    (GaussianChaosCoefficients.coefficient D basis n F)‖ ^ 2 ≤ ‖F.val‖ ^ 2
  rw [HilbertWienerTransport.norm_integral_sq]
  exact hn

/-- Actual nth scalar chaos projection on unchanged original ambient L². -/
def projection (n : ℕ) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (NoiseL2 D).subtypeL.comp ((noiseGrade D basis n).comp (noiseProjection D))

/-- Every original ambient scalar chaos projection is genuinely contractive. -/
theorem norm_projection_le (n : ℕ) (F : Lp ℝ 2 P) : ‖projection D basis n F‖ ≤ ‖F‖ :=
  (norm_noiseGrade_le D basis n (noiseProjection D F)).trans
    ((NoiseL2 D).norm_orthogonalProjectionOnto_apply_le F)

/-- On original noise L² the ambient projection is the actual extracted grade. -/
theorem projection_noise (n : ℕ) (F : NoiseL2 D) :
    projection D basis n F.val = (noiseGrade D basis n F).val := by
  change (noiseGrade D basis n (noiseProjection D F.val)).val = _
  rw [noiseProjection_noise]

/-- The realized extraction fixes every genuine original kernel of its own grade. -/
theorem noiseGrade_grade (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    noiseGrade D basis n (gradeIntegral D basis n f) = gradeIntegral D basis n f := by
  change gradeIntegral D basis n
    (GaussianChaosCoefficients.coefficient D basis n (gradeIntegral D basis n f)) = _
  rw [GaussianChaosCoefficients.coefficient_grade]
  exact congrArg (gradeIntegral D basis n) (DirectSum.of_eq_same _ _)

/-- Actual extraction annihilates every distinct original chaos grade. -/
theorem noiseGrade_grade_ne (n m : ℕ) (hnm : n ≠ m)
    (f : HilbertWienerTransport.Kernel H m) :
    noiseGrade D basis n (gradeIntegral D basis m f) = 0 := by
  change gradeIntegral D basis n
    (GaussianChaosCoefficients.coefficient D basis n (gradeIntegral D basis m f)) = 0
  rw [GaussianChaosCoefficients.coefficient_grade]
  simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hnm, map_zero]

/-- The ambient projection fixes the actual original nth multiple Wiener integral. -/
theorem projection_grade (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    projection D basis n (HilbertWienerTransport.integral D basis n f) =
      HilbertWienerTransport.integral D basis n f := by
  change projection D basis n (gradeIntegral D basis n f).val = _
  rw [projection_noise, noiseGrade_grade]
  rfl

/-- The ambient projection kills every distinct actual multiple-integral grade. -/
theorem projection_grade_ne (n m : ℕ) (hnm : n ≠ m)
    (f : HilbertWienerTransport.Kernel H m) :
    projection D basis n (HilbertWienerTransport.integral D basis m f) = 0 := by
  change projection D basis n (gradeIntegral D basis m f).val = 0
  rw [projection_noise, noiseGrade_grade_ne D basis n m hnm, Submodule.coe_zero]

/-- The projected random variable has exactly the original all-W noise information. -/
theorem projection_mem (n : ℕ) (F : Lp ℝ 2 P) : projection D basis n F ∈ NoiseL2 D :=
  (noiseGrade D basis n (noiseProjection D F)).property

/-- All actual projected grades genuinely sum to EVERY original-noise scalar class. -/
theorem hasSum_projection_noise (F : NoiseL2 D) :
    HasSum (fun n ↦ projection D basis n F.val) F.val := by
  have h := GaussianChaosCoefficients.hasSum_coefficients D basis F
  change HasSum (fun n ↦ (gradeIntegral D basis n
    (GaussianChaosCoefficients.coefficient D basis n F)).val) F.val at h
  simpa only [projection_noise, noiseGrade, ContinuousLinearMap.comp_apply] using h

/-- For arbitrary ambient data the true sum is its original-noise projection, not ambient data. -/
theorem hasSum_projection (F : Lp ℝ 2 P) :
    HasSum (fun n ↦ projection D basis n F) (noiseProjection D F).val := by
  have h := GaussianChaosCoefficients.hasSum_coefficients D basis (noiseProjection D F)
  exact h

/-- The actual ambient nth chaos projection has operator norm at most one. -/
theorem norm_projection (n : ℕ) : ‖projection D basis n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun F ↦ by simpa only [one_mul] using norm_projection_le D basis n F)

/-- The actual original nth chaos projection is idempotent. -/
theorem projection_idem (n : ℕ) (F : Lp ℝ 2 P) :
    projection D basis n (projection D basis n F) = projection D basis n F :=
  projection_grade D basis n
    (GaussianChaosCoefficients.coefficient D basis n (noiseProjection D F))

/-- Distinct actual original chaos projections have zero composition. -/
theorem projection_projection_ne (n m : ℕ) (hnm : n ≠ m) (F : Lp ℝ 2 P) :
    projection D basis n (projection D basis m F) = 0 :=
  projection_grade_ne D basis n m hnm
    (GaussianChaosCoefficients.coefficient D basis m (noiseProjection D F))

/-- Pairing with any genuine nth original grade is retained exactly. -/
theorem inner_projection_grade (n : ℕ) (F : Lp ℝ 2 P)
    (g : HilbertWienerTransport.Kernel H n) :
    inner ℝ (projection D basis n F) (HilbertWienerTransport.integral D basis n g) =
      inner ℝ F (HilbertWienerTransport.integral D basis n g) := by
  have hp := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
    (gradeIntegral D basis n g) F
  have hc := WienerDivergenceDomain.inner_noise_grade D basis (noiseProjection D F) n g
  change inner ℝ (noiseProjection D F).val (gradeIntegral D basis n g).val = _ at hc
  change inner ℝ (HilbertWienerTransport.integral D basis n
    (GaussianChaosCoefficients.coefficient D basis n (noiseProjection D F)))
    (HilbertWienerTransport.integral D basis n g) = _
  rw [HilbertWienerTransport.inner_integral]
  exact hc.symm.trans hp

/-- The actual ambient nth chaos projection is self-adjoint in the real inner product. -/
theorem inner_projection_left_eq_right (n : ℕ) (F G : Lp ℝ 2 P) :
    inner ℝ (projection D basis n F) G = inner ℝ F (projection D basis n G) := by
  have hF := inner_projection_grade D basis n G
    (GaussianChaosCoefficients.coefficient D basis n (noiseProjection D F))
  have hG := inner_projection_grade D basis n F
    (GaussianChaosCoefficients.coefficient D basis n (noiseProjection D G))
  change inner ℝ (projection D basis n G) (projection D basis n F) =
    inner ℝ G (projection D basis n F) at hF
  change inner ℝ (projection D basis n F) (projection D basis n G) =
    inner ℝ F (projection D basis n G) at hG
  exact (real_inner_comm _ _).trans (hF.symm.trans ((real_inner_comm _ _).trans hG))

/-- Its genuine range is exactly the range of the SAME original nth Wiener integral. -/
theorem projection_range (n : ℕ) :
    LinearMap.range (projection D basis n).toLinearMap =
      LinearMap.range (HilbertWienerTransport.integral D basis n).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨F, rfl⟩
    exact ⟨GaussianChaosCoefficients.coefficient D basis n (noiseProjection D F), rfl⟩
  · rintro _ ⟨f, rfl⟩
    exact ⟨HilbertWienerTransport.integral D basis n f, projection_grade D basis n f⟩

end BCCK.ScalarChaosProjection
