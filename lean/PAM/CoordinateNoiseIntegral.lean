module

public import PAM.FullPredictableIntegral
public import PAM.PartitionItoIdentification

/-!
# Coordinate noise as an actual deterministic stochastic integral

The spatial vector of the coordinate noise at `z` is the embedded physical
vector `δ_z / G.mass z`. Its deterministic cutoff integrates to the original
noise coordinate, including time zero and covariance-null coordinates.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace PAM.CoordinateNoiseIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The physical coordinate vector has the inverse of the original full vertex mass. -/
def vector (z : V) : SpatialCovarianceHilbert.Hilbert
    (SpatialCovarianceHilbert.ofGraphNoise G N) :=
  SpatialCovarianceHilbert.embed (SpatialCovarianceHilbert.ofGraphNoise G N)
    (SpatialCovarianceHilbert.single (SpatialCovarianceHilbert.ofGraphNoise G N)
      z (G.mass z)⁻¹)

/-- The full physical masses cancel once, giving the original raw covariance. -/
theorem inner_vector_vector (y z : V) :
    inner ℝ (vector G N y) (vector G N z) = N.covariance y z := by
  rw [vector, vector, SpatialCovarianceHilbert.inner_embed_single]
  change (G.mass y)⁻¹ * (G.mass z)⁻¹ * N.covariance y z * G.mass y * G.mass z = _
  calc
    _ = N.covariance y z * ((G.mass y)⁻¹ * G.mass y) *
        ((G.mass z)⁻¹ * G.mass z) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ (show G.mass y ≠ 0 from ne_of_gt (G.mass_pos y)),
        inv_mul_cancel₀ (show G.mass z ≠ 0 from ne_of_gt (G.mass_pos z)), mul_one, mul_one]

/-- Coordinate-vector energy is the original covariance diagonal. -/
theorem norm_vector_sq (z : V) : ‖vector G N z‖ ^ 2 = N.covariance z z := by
  rw [← real_inner_self_eq_norm_sq, inner_vector_vector]

/-- A zero-variance coordinate is exactly a zero spatial Hilbert vector. -/
theorem vector_eq_zero_iff (z : V) :
    vector G N z = 0 ↔ N.covariance z z = 0 := by
  rw [← norm_vector_sq G N z, sq_eq_zero_iff, norm_eq_zero]

/-- Every original Gaussian coordinate has genuine L² membership. -/
theorem memLp_noise (T : ℝ≥0) (z : V) : MemLp (N.W T z) 2 μ :=
  (N.gaussian.hasGaussianLaw_eval (T, z)).memLp_two

/-- The original coordinate noise vanishes at time zero almost everywhere. -/
theorem noise_zero_ae (z : V) : N.W 0 z =ᵐ[μ] 0 := by
  apply (PartitionItoIdentification.integral_sq_eq_zero_iff (memLp_noise N 0 z)).mp
  simpa only [pow_two, NNReal.coe_zero, min_self, zero_mul] using N.moment 0 0 z z

/-- Covariance degeneracy is preserved by the actual noise at every fixed time. -/
theorem noise_zero_covariance_ae (T : ℝ≥0) (z : V) (hz : N.covariance z z = 0) :
    N.W T z =ᵐ[μ] 0 := by
  apply (PartitionItoIdentification.integral_sq_eq_zero_iff (memLp_noise N T z)).mp
  simpa only [pow_two, min_self, hz, mul_zero] using N.moment T T z z

variable [μ.IsComplete]

/-- The intrinsic elementary coefficient is one: it already includes physical mass. -/
def atom (T : ℝ≥0) (z : V) : IntrinsicSimpleIntegral.Atom N where
  left := 0
  right := T
  ordered := bot_le
  site := z
  coefficient := fun _ ↦ 1
  measurable := measurable_const
  memLp := by
    have := N.gaussian.isProbabilityMeasure
    exact memLp_const 1

/-- A single deterministic coordinate increment in the original elementary domain. -/
def cutoffRaw (T : ℝ≥0) (z : V) : IntrinsicSimpleIntegral.Raw N :=
  Finsupp.single (atom N T z) 1

/-- The actual deterministic finite cutoff of the coordinate spatial vector. -/
def cutoff (T : ℝ≥0) (z : V) : ElementaryPredictableLp.Target G N :=
  ElementaryPredictableLp.rawMap G N (cutoffRaw N T z)

/-- The cutoff has its deterministic physical field as a product-a.e. representative. -/
theorem cutoff_ae_eq (T : ℝ≥0) (z : V) :
    (cutoff G N T z).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (Ioc 0 T ×ˢ (univ : Set Ω)).indicator (fun _ ↦ vector G N z) := by
  filter_upwards [ElementaryPredictableLp.rawLp_ae_eq G N (cutoffRaw N T z)] with p hp
  change ElementaryPredictableLp.rawLp G N (cutoffRaw N T z) p = _
  rw [hp]
  simp only [cutoffRaw, ElementarySpatialField.fieldMap,
    Finsupp.linearCombination_single, one_smul, ElementarySpatialField.atomField,
    ElementarySpatialField.atomVector, atom]
  have hv : vector G N z = (G.mass z)⁻¹ •
      SpatialCovarianceHilbert.embed (SpatialCovarianceHilbert.ofGraphNoise G N)
        (SpatialCovarianceHilbert.single (SpatialCovarianceHilbert.ofGraphNoise G N) z 1) :=
    SpatialCovarianceHilbert.embed_single_smul _ z _
  rw [hv]
  by_cases ht : p.1 ∈ Ioc 0 T
  · simp [PredictableStep.step, ht]
  · simp [PredictableStep.step, ht]

/-- Integration of the deterministic cutoff is the original coordinate noise a.e. -/
theorem integral_cutoff_ae_eq (T : ℝ≥0) (z : V) :
    FullPredictableIntegral.integral G N (cutoff G N T z) =ᵐ[μ] N.W T z := by
  rw [cutoff, FullPredictableIntegral.integral_rawMap]
  filter_upwards [IntrinsicSimpleIntegral.integralMap_ae_eq N (cutoffRaw N T z),
    noise_zero_ae N z] with ω hω hz
  simpa [cutoffRaw, IntrinsicSimpleIntegral.rawIntegralMap,
    IntrinsicSimpleIntegral.atomIntegral, atom, hz] using hω

/-- The original coordinate noise as its genuine scalar L² class. -/
def noiseLp (T : ℝ≥0) (z : V) : Lp ℝ 2 μ :=
  (memLp_noise N T z).toLp (N.W T z)

omit [μ.IsComplete] in
/-- The scalar L² class retains the original Gaussian coordinate almost everywhere. -/
theorem noiseLp_ae_eq (T : ℝ≥0) (z : V) : noiseLp N T z =ᵐ[μ] N.W T z :=
  (memLp_noise N T z).coeFn_toLp

/-- Exact equality of the stochastic L² integral and the original coordinate-noise class. -/
theorem integral_cutoff (T : ℝ≥0) (z : V) :
    FullPredictableIntegral.integral G N (cutoff G N T z) = noiseLp N T z := by
  apply Lp.ext
  exact (integral_cutoff_ae_eq G N T z).trans (noiseLp_ae_eq N T z).symm

end PAM.CoordinateNoiseIntegral
