module
public import BCCK.WienerVectorCoefficients

/-! # Uniqueness of actual original homogeneous vector expansions

Continuous coefficient extraction on the constructed original Hilbert sum
recovers every convergent original row expansion. No factorial summability
premise is needed to prove uniqueness or its consequent energy and domain formula.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct Topology ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace BCCK.WienerVectorExpansionUniqueness
open FiniteWienerPolynomials WienerDivergenceRows WienerVectorCoefficients
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "CE" => WienerVectorCompleteness.equivalence D basis
local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩
local instance rowTensorBounded (n : ℕ) : IsBoundedSMul ℝ
    (T ⊗[ℝ] PAM.OrderedWienerTensor.SymmetricPower T n) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
    (E := T ⊗[ℝ] PAM.OrderedWienerTensor.SymmetricPower T n)
local instance rowsNormedSpace (n : ℕ) : NormedSpace ℝ (Rows (H := H) n) :=
  Completion.instNormedSpace ℝ (T ⊗[ℝ] PAM.OrderedWienerTensor.SymmetricPower T n)

/-- Actual unnormalized coefficient extraction is a bounded original-vector-noise map. -/
def coefficientL (n : ℕ) : WienerVectorNoise.Space D →L[ℝ] Rows (H := H) n :=
  (Real.sqrt (n.factorial : ℝ))⁻¹ • ((lp.evalCLM ℝ (fun n ↦ Rows (H := H) n) 2 n).comp
    (CE).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The actual bounded coefficient map gives the constructed original unnormalized coefficient. -/
theorem coefficientL_apply (n : ℕ) (F : WienerVectorNoise.Space D) :
    coefficientL D basis n F = coefficient D basis F n := rfl

/-- The actual coefficient equivalence retains every literal original homogeneous field. -/
theorem equivalence_field (n : ℕ) (c : Rows (H := H) n) :
    CE (WienerVectorNoise.field D basis n c) = lp.single 2 n (Real.sqrt (n.factorial : ℝ) • c) := by
  apply (CE).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  change WienerVectorNoise.field D basis n c =
    (WienerVectorCompleteness.hilbertSum D basis).linearIsometryEquiv.symm
      (lp.single 2 n (Real.sqrt (n.factorial : ℝ) • c))
  rw [IsHilbertSum.linearIsometryEquiv_symm_apply_single,
    WienerVectorCompleteness.normalized_eq, map_smul, smul_smul,
    inv_mul_cancel₀ (PAM.WienerDamping.sqrt_factorial_pos n).ne', one_smul]

/-- Actual extraction on a homogeneous field recovers its genuine row coefficient. -/
theorem coefficient_field_same (n : ℕ) (c : Rows (H := H) n) :
    coefficientL D basis n (WienerVectorNoise.field D basis n c) = c := by
  rw [coefficientL_apply, coefficient, equivalence_field, lp.single_apply_self, smul_smul,
    inv_mul_cancel₀ (PAM.WienerDamping.sqrt_factorial_pos n).ne', one_smul]

/-- Actual coefficient extraction annihilates every different homogeneous field degree. -/
theorem coefficient_field_ne (n m : ℕ) (hnm : n ≠ m) (c : Rows (H := H) m) :
    coefficientL D basis n (WienerVectorNoise.field D basis m c) = 0 := by
  rw [coefficientL_apply, coefficient, equivalence_field, lp.single_apply_ne _ _ _ hnm, smul_zero]

/-- EVERY convergent actual original vector-row expansion has the genuine canonical coefficients. -/
theorem coefficient_of_hasSum (F : WienerVectorNoise.Space D) (c : (n : ℕ) → Rows (H := H) n)
    (hc : HasSum (fun n ↦ WienerDivergenceRows.field D basis n (c n)) F.val) (n : ℕ) :
    coefficient D basis F n = c n := by
  have hs : HasSum (fun m ↦ WienerVectorNoise.field D basis m (c m)) F :=
    (Topology.IsInducing.hasSum_iff
      (g := (WienerVectorNoise.Space D).subtypeL.toAddMonoidHom)
      (show Topology.IsInducing
        ((WienerVectorNoise.Space D).subtypeL.toAddMonoidHom :
          WienerVectorNoise.Space D → Lp T 2 P) from
        Topology.IsEmbedding.subtypeVal.isInducing)
      (fun m ↦ WienerVectorNoise.field D basis m (c m)) F).mp
        (by
          change HasSum (fun m ↦ (WienerVectorNoise.field D basis m (c m)).val) F.val
          simpa only [WienerVectorNoise.coe_field] using hc)
  have hm := (coefficientL D basis n).hasSum hs
  have he : (∑' m, coefficientL D basis n (WienerVectorNoise.field D basis m (c m))) =
      coefficientL D basis n (WienerVectorNoise.field D basis n (c n)) := by
    apply tsum_eq_single n
    intro m hmn
    exact coefficient_field_ne D basis n m hmn.symm (c m)
  exact hm.tsum_eq.symm.trans (he.trans (coefficient_field_same D basis n (c n)))

/-- Any actual convergent original row expansion has the exact original factorial HasSum energy. -/
theorem hasSum_energy_of_hasSum (F : WienerVectorNoise.Space D)
    (c : (n : ℕ) → Rows (H := H) n)
    (hc : HasSum (fun n ↦ WienerDivergenceRows.field D basis n (c n)) F.val) :
    HasSum (fun n ↦ (n.factorial : ℝ) * ‖c n‖ ^ 2) (‖F‖ ^ 2) := by
  simpa only [coefficient_of_hasSum D basis F c hc] using hasSum_energy D basis F

/-- The full original divergence criterion holds for ANY actual convergent row expansion. -/
theorem mem_domain_iff_of_hasSum (F : WienerVectorNoise.Space D)
    (c : (n : ℕ) → Rows (H := H) n)
    (hc : HasSum (fun n ↦ WienerDivergenceRows.field D basis n (c n)) F.val) :
    F.val ∈ (GaussianDivergence.divergence D basis).domain ↔
      Summable (fun n ↦ ((n + 1).factorial : ℝ) *
        ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))‖ ^ 2) := by
  simpa only [coefficient_of_hasSum D basis F c hc] using mem_domain_iff D basis F

end BCCK.WienerVectorExpansionUniqueness
