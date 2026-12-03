module

public import BCCK.HilbertWienerFirst
public import BCCK.IsonormalData

/-! # The first Wiener integral of the given original isonormal noise

All stochastic quantities stay on the original Ω/P. The spatial presentation
uses the same literal inner product and unit masses, independently of how the
isonormal family was realized. Genuine interval density identifies the entire
first integral with the given W, not just its Gaussian distribution.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenHilbertWienerFirst
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise

/-- Exact original Hilbert/time equivalence: covariance is literally inner H in both presentations. -/
def temporalEquivalence : PAM.OrderedWienerFirst.Domain G N ≃ₗᵢ[ℝ] TemporalNoise.Space H :=
  HilbertWienerFirst.temporalEquivalence basis

omit [P.IsComplete] in
/-- The same original interval test is retained, without changing the source noise or its law. -/
theorem temporalEquivalence_cutoff (a b : ℝ≥0) (v : H) :
    temporalEquivalence D basis (PAM.OrderedWienerFirst.cutoff G N a b v) =
      ElementaryTemporalIntegral.interval a b v :=
  HilbertWienerFirst.temporalEquivalence_cutoff basis a b v

omit [P.IsComplete] in
/-- The actual generic coordinate class is exactly the given W interval class on original Ω/P. -/
theorem coordinate_noise_eq (t : ℝ≥0) (v : H) :
    PAM.CoordinateNoiseIntegral.noiseLp N t v =
      D.isometry (ElementaryTemporalIntegral.interval 0 t v) := by
  apply Lp.ext
  exact (PAM.CoordinateNoiseIntegral.noiseLp_ae_eq N t v).trans (D.noise_ae _).symm

/-- The source isonormal map pulled back through the actual temporal correspondence. -/
def pulledNoise : PAM.OrderedWienerFirst.Domain G N →ₗᵢ[ℝ] Lp ℝ 2 P :=
  D.isometry.comp (temporalEquivalence D basis).toLinearIsometry

/-- Original first integrals agree on every interval, including empty intervals. -/
theorem integral_cutoff_eq (a b : ℝ≥0) (v : H) :
    PAM.OrderedWienerFirst.integral G N (PAM.OrderedWienerFirst.cutoff G N a b v) =
      pulledNoise D basis (PAM.OrderedWienerFirst.cutoff G N a b v) := by
  by_cases hab : a ≤ b
  · change _ = D.isometry (temporalEquivalence D basis (PAM.OrderedWienerFirst.cutoff G N a b v))
    rw [temporalEquivalence_cutoff, PAM.OrderedWienerFirst.integral_cutoff G N a b hab,
      coordinate_noise_eq, coordinate_noise_eq, ← map_sub,
      PredictableRowIntegral.interval_split 0 a b (by positivity) hab v, add_sub_cancel_left]
  · have hz : PAM.OrderedWienerFirst.cutoff G N a b v = 0 := by
      unfold PAM.OrderedWienerFirst.cutoff
      simp only [Ioc_eq_empty_of_le (le_of_not_ge hab), indicatorConstLp_empty]
    rw [hz, map_zero, map_zero]

/-- Actual density identifies the full first integral with the given original isonormal map. -/
theorem integral_eq_noise (g : PAM.OrderedWienerFirst.Domain G N) :
    PAM.OrderedWienerFirst.integral G N g = D.isometry (temporalEquivalence D basis g) := by
  let A : PAM.OrderedWienerFirst.Domain G N →L[ℝ] Lp ℝ 2 P :=
    (PAM.OrderedWienerFirst.integral G N).toContinuousLinearMap - (pulledNoise D basis).toContinuousLinearMap
  have hall : g ∈ A.ker := PAM.OrderedWienerDensity.mem_of_cutoffs G N A.ker A.isClosed_ker
    (fun a b v ↦ by
      change PAM.OrderedWienerFirst.integral G N (PAM.OrderedWienerFirst.cutoff G N a b v) -
        pulledNoise D basis (PAM.OrderedWienerFirst.cutoff G N a b v) = 0
      exact sub_eq_zero.mpr (integral_cutoff_eq D basis a b v)) g
  exact sub_eq_zero.mp hall

/-- Every given original W test is an actual generic first integral on the SAME original Ω/P. -/
theorem integral_symm_eq (f : TemporalNoise.Space H) :
    PAM.OrderedWienerFirst.integral G N ((temporalEquivalence D basis).symm f) = D.isometry f := by
  rw [integral_eq_noise, LinearIsometryEquiv.apply_symm_apply]

/-- The full actual first integral retains the literal given raw observable almost surely. -/
theorem integral_ae (g : PAM.OrderedWienerFirst.Domain G N) :
    PAM.OrderedWienerFirst.integral G N g =ᵐ[P] D.W (temporalEquivalence D basis g) := by
  rw [integral_eq_noise]
  exact D.noise_ae _

end BCCK.GivenHilbertWienerFirst
