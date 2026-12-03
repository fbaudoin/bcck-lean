module
public import BCCK.WienerVectorCompleteness
public import BCCK.WienerDivergenceDomain

/-! # Actual factorial row coefficients and the full original vector divergence domain

Every original-noise-measurable square-integrable temporal vector field has
its genuine unnormalized row expansion. The proved represented-row criterion
therefore applies to every field in this original noise space, with its exact
full-symmetrized creation energy. Unrelated ambient randomness is not included.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct Topology ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace BCCK.WienerVectorCoefficients
open FiniteWienerPolynomials WienerDivergenceRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "CE" => WienerVectorCompleteness.equivalence D basis
local instance rowTensorBounded (n : ℕ) : IsBoundedSMul ℝ
    (T ⊗[ℝ] PAM.OrderedWienerTensor.SymmetricPower T n) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
    (E := T ⊗[ℝ] PAM.OrderedWienerTensor.SymmetricPower T n)
local instance rowsNormedSpace (n : ℕ) : NormedSpace ℝ (Rows (H := H) n) :=
  Completion.instNormedSpace ℝ (T ⊗[ℝ] PAM.OrderedWienerTensor.SymmetricPower T n)

/-- Actual unnormalized homogeneous row coefficient of every original vector noise field. -/
def coefficient (F : WienerVectorNoise.Space D) (n : ℕ) : Rows (H := H) n :=
  (Real.sqrt (n.factorial : ℝ))⁻¹ • CE F n

/-- Factorial coefficient energy is precisely the genuine normalized coefficient energy. -/
theorem weighted_norm_coefficient (F : WienerVectorNoise.Space D) (n : ℕ) :
    (n.factorial : ℝ) * ‖coefficient D basis F n‖ ^ 2 = ‖CE F n‖ ^ 2 := by
  rw [coefficient, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _

/-- Actual unnormalized coefficient fields equal the genuine normalized summands. -/
theorem field_coefficient (F : WienerVectorNoise.Space D) (n : ℕ) :
    WienerVectorNoise.field D basis n (coefficient D basis F n) =
      WienerVectorCompleteness.normalized D basis n (CE F n) := by
  rw [coefficient, map_smul, WienerVectorCompleteness.normalized_eq]

/-- Every original vector noise field has its actual unnormalized unconditional row expansion. -/
theorem hasSum_field (F : WienerVectorNoise.Space D) :
    HasSum (fun n ↦ WienerVectorNoise.field D basis n (coefficient D basis F n)) F := by
  simpa only [field_coefficient] using WienerVectorCompleteness.hasSum_normalized D basis F

/-- The same actual expansion holds in the unchanged original ambient temporal-vector L². -/
theorem hasSum_ambient (F : WienerVectorNoise.Space D) :
    HasSum (fun n ↦ WienerDivergenceRows.field D basis n (coefficient D basis F n)) F.val := by
  have h := (WienerVectorNoise.Space D).subtypeL.hasSum (hasSum_field D basis F)
  change HasSum (fun n ↦ (WienerVectorNoise.field D basis n
    (coefficient D basis F n)).val) F.val at h
  simpa only [WienerVectorNoise.coe_field] using h

/-- Every actual original vector field has its exact n!-weighted coefficient Parseval energy. -/
theorem hasSum_energy (F : WienerVectorNoise.Space D) :
    HasSum (fun n ↦ (n.factorial : ℝ) * ‖coefficient D basis F n‖ ^ 2) (‖F‖ ^ 2) := by
  simpa only [weighted_norm_coefficient] using
    WienerVectorCompleteness.hasSum_energy_normalized D basis F

/-- Full divergence-domain criterion for EVERY actual original-noise-measurable vector field. -/
theorem mem_domain_iff (F : WienerVectorNoise.Space D) :
    F.val ∈ (GaussianDivergence.divergence D basis).domain ↔
      Summable (fun n ↦ ((n + 1).factorial : ℝ) *
        ‖HilbertSymmetrization.projection T (n + 1)
          (tensor (H := H) n (coefficient D basis F n))‖ ^ 2) := by
  rw [← (hasSum_ambient D basis F).tsum_eq]
  exact WienerDivergenceDomain.mem_domain_iff D basis (coefficient D basis F)
    (hasSum_energy D basis F).summable

/-- The actual original divergence is its genuine positive-order symmetric creation series. -/
theorem divergence_eq_tsum (F : WienerVectorNoise.Space D)
    (hF : F.val ∈ (GaussianDivergence.divergence D basis).domain) :
    GaussianDivergence.divergence D basis ⟨F.val, hF⟩ =
      ∑' n, output D basis n (coefficient D basis F n) := by
  obtain ⟨hu, hv⟩ := WienerDivergenceSeries.divergence_sum D basis (coefficient D basis F)
    (hasSum_energy D basis F).summable ((mem_domain_iff D basis F).mp hF)
  simpa only [(hasSum_ambient D basis F).tsum_eq] using hv

/-- Exact original divergence energy retains the FULL symmetric projection and (n+1)!. -/
theorem hasSum_divergence_energy (F : WienerVectorNoise.Space D)
    (hF : F.val ∈ (GaussianDivergence.divergence D basis).domain) :
    HasSum (fun n ↦ ((n + 1).factorial : ℝ) *
      ‖HilbertSymmetrization.projection T (n + 1)
        (tensor (H := H) n (coefficient D basis F n))‖ ^ 2)
      (‖GaussianDivergence.divergence D basis ⟨F.val, hF⟩‖ ^ 2) := by
  rw [divergence_eq_tsum]
  exact WienerDivergenceSeries.hasSum_output_energy D basis (coefficient D basis F)
    ((mem_domain_iff D basis F).mp hF)

end BCCK.WienerVectorCoefficients
