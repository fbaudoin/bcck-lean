module

public import BCCK.ContinuousHilbertNoise
public import PAM.GraphSpatialCovariance

/-! # An exact Hilbert-vector presentation for generic Gaussian foundations

Indices here are genuine Hilbert test vectors, never points of the source
space. Unit auxiliary masses merely present their original inner product.
The actual covariance-null completion is proved onto the original Hilbert
space. No graph generator or graph application theorem is used.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped Topology BigOperators
noncomputable section
namespace BCCK.HilbertNoisePresentation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Auxiliary unit masses, with no dynamics used anywhere in the presentation. -/
def unitMass : PAM.LocallyFiniteGraph.WeightedGraph H where
  conductance x := Finsupp.single x 1
  symmetric := by
    intro x y
    classical
    simp only [Finsupp.single_apply]
    split_ifs <;> simp_all
  nonneg := by
    intro x y
    classical
    simp only [Finsupp.single_apply]
    split_ifs <;> norm_num
  mass_pos := by
    intro x
    simp

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Every auxiliary index has literal unit mass. -/
@[simp] theorem mass_eq_one (v : H) : (unitMass (H := H)).mass v = 1 := by
  simp [PAM.LocallyFiniteGraph.WeightedGraph.mass, unitMass]

/-- Actual noise covariance on all genuine Hilbert vectors. -/
abbrev geometry := PAM.SpatialCovarianceHilbert.ofGraphNoise
  (unitMass (H := H)) (ContinuousHilbertNoise.indexedNoise basis)

/-- Sum of the actual indexed Hilbert vectors, with their real coefficients. -/
def sumVectors : PAM.SpatialCovarianceHilbert.Finite (geometry basis) →ₗ[ℝ] H :=
  Finsupp.linearCombination ℝ (fun v : H ↦ v)

/-- The auxiliary covariance form is exactly the original Hilbert pairing of sums. -/
theorem inner_sumVectors (f g : PAM.SpatialCovarianceHilbert.Finite (geometry basis)) :
    inner ℝ (sumVectors basis f) (sumVectors basis g) =
      PAM.SpatialCovarianceHilbert.pairing (geometry basis) f g := by
  classical
  change inner ℝ (f.sum (fun v a ↦ a • v)) (g.sum (fun v a ↦ a • v)) = _
  simp only [Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    PAM.SpatialCovarianceHilbert.pairing, PAM.SpatialCovarianceHilbert.physical]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  change (show H →₀ ℝ from g) w * ((show H →₀ ℝ from f) v * inner ℝ v w) =
    (show H →₀ ℝ from f) v * (show H →₀ ℝ from g) w * inner ℝ v w * (unitMass (H := H)).mass v * (unitMass (H := H)).mass w
  rw [mass_eq_one, mass_eq_one]
  ring

/-- Genuine isometry before separation, including every covariance-null relation. -/
def finiteIsometry : PAM.SpatialCovarianceHilbert.Finite (geometry basis) →ₗᵢ[ℝ] H where
  __ := sumVectors basis
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, inner_sumVectors]
    exact real_inner_self_eq_norm_sq f

/-- The actual null quotient maps isometrically into the original Hilbert space. -/
def quotientIsometry : PAM.SpatialCovarianceHilbert.NullQuotient (geometry basis) →ₗᵢ[ℝ] H where
  __ := SeparationQuotient.liftCLM (finiteIsometry basis).toContinuousLinearMap
    (fun f g h ↦ dist_eq_zero.mp (by
      change dist ((finiteIsometry basis) f) ((finiteIsometry basis) g) = 0
      rw [(finiteIsometry basis).isometry.dist_eq]
      exact Metric.inseparable_iff.mp h))
  norm_map' q := by
    obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk q
    exact (finiteIsometry basis).norm_map f

/-- The original covariance completion has an actual isometric Hilbert realization. -/
def realization : PAM.SpatialCovarianceHilbert.Hilbert (geometry basis) →ₗᵢ[ℝ] H :=
  (quotientIsometry basis).fromCompletion

/-- Original finite sums are retained exactly by the completion. -/
theorem realization_embed (f : PAM.SpatialCovarianceHilbert.Finite (geometry basis)) :
    realization basis (PAM.SpatialCovarianceHilbert.embed (geometry basis) f) = sumVectors basis f := by
  rw [realization, PAM.SpatialCovarianceHilbert.embed]
  change (quotientIsometry basis).fromCompletion
    ((SeparationQuotient.mk f : PAM.SpatialCovarianceHilbert.NullQuotient (geometry basis)) :
      PAM.SpatialCovarianceHilbert.Hilbert (geometry basis)) = _
  rw [LinearIsometry.fromCompletion_apply_coe]
  rfl

/-- Every original Hilbert vector has a literal single-vector preimage, so nothing is lost. -/
theorem surjective_realization : Function.Surjective (realization basis) := by
  intro v
  refine ⟨PAM.SpatialCovarianceHilbert.embed (geometry basis)
    (PAM.SpatialCovarianceHilbert.single (geometry basis) v 1), ?_⟩
  rw [realization_embed]
  change (Finsupp.single v (1 : ℝ)).sum (fun v a ↦ a • v) = v
  simp

/-- Canonical onto correspondence, proved for every original Hilbert space. -/
def equivalence : PAM.SpatialCovarianceHilbert.Hilbert (geometry basis) ≃ₗᵢ[ℝ] H :=
  LinearIsometryEquiv.ofSurjective (realization basis) (surjective_realization basis)

end BCCK.HilbertNoisePresentation
