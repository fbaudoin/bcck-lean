module
public import BCCK.DeterministicPolarization
public import BCCK.GivenWickPolynomial
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
/-! # Actual Wiener integrals of completed supported symmetric tensors

Original supported directions generate their literal noise sigma algebra.
Actual diagonal Wick polynomials lie in its original L² measurable subspace;
closedness and deterministic diagonal density extend this to every completed
supported symmetric tensor. The codRestricted integral preserves its exact
original ambient value, on the same Ω/P and without a supplied measurability premise.
-/
@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.SupportedWienerSigma
open PAM.OrderedWienerTensor

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "I" => HilbertWienerTransport.integral D basis
local notation "W" => GivenWickSeries.term D basis

omit [CompleteSpace H] [P.IsComplete] in
/-- Every original supported direction is measurable in its all-test source sigma algebra. -/
theorem measurable_supported_noise (A : Set ℝ) (h : TemporalNoise.supported (H := H) A) :
    Measurable[D.supportedSigma A] (D.W (h : T)) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le h le_rfl

/-- The actual original diagonal chaos is supported-noise measurable. -/
theorem integral_diagonal_mem (A : Set ℝ) (n : ℕ)
    (h : TemporalNoise.supported (H := H) A) :
    I n (PAM.WienerDiagonalTensor.diagonal T n (h : T)) ∈
      lpMeas ℝ ℝ (D.supportedSigma A) 2 P := by
  have hp : Measurable (fun q : ℝ ↦ PAM.WickPolynomial.coefficient q (‖(h : T)‖^2) n) :=
    PAM.WickSeries.measurable_coefficient (X := id) (v := fun _ ↦ ‖(h : T)‖^2)
      measurable_id measurable_const n
  have hpoly := hp.comp (measurable_supported_noise D A h)
  have ht : W (h : T) n ∈ lpMeas ℝ ℝ (D.supportedSigma A) 2 P := by
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    exact ⟨_,hpoly.stronglyMeasurable,GivenWickPolynomial.term_ae D basis (h : T) n⟩
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have he : (n.factorial : ℝ) • W (h : T) n =
      I n (PAM.WienerDiagonalTensor.diagonal T n (h : T)) := by
    unfold GivenWickSeries.term
    rw [smul_smul,mul_inv_cancel₀ hf,one_smul]
  rw [← he]
  exact (lpMeas ℝ ℝ (D.supportedSigma A) 2 P).smul_mem _ ht

omit [CompleteSpace H] in
/-- Actual completed tensor transport keeps the unscaled original diagonal. -/
theorem symmetricMap_diagonal {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →ₗᵢ[ℝ] T) (n : ℕ) (h : V) :
    HilbertTensorTransport.symmetricMap J n (PAM.WienerDiagonalTensor.diagonal V n h) =
      PAM.WienerDiagonalTensor.diagonal T n (J h) := by
  apply Subtype.ext
  change HilbertTensorTransport.completedMap J n
    (PAM.WienerDiagonalTensor.diagonal V n h).val = _
  rw [PAM.WienerDiagonalTensor.val_diagonal,HilbertTensorTransport.completedMap_pure,
    PAM.WienerDiagonalTensor.val_diagonal]

/-- Every completed supported symmetric tensor has a source-noise measurable integral. -/
theorem integral_supported_mem (A : Set ℝ) (n : ℕ)
    (f : SymmetricPower (TemporalNoise.supported (H := H) A) n) :
    I n (HilbertTensorTransport.symmetricMap
      (TemporalNoise.supported (H := H) A).subtypeₗᵢ n f) ∈
        lpMeas ℝ ℝ (D.supportedSigma A) 2 P := by
  let J := (TemporalNoise.supported (H := H) A).subtypeₗᵢ
  let L := (I n).comp (HilbertTensorTransport.symmetricMap J n).toContinuousLinearMap
  let M := (lpMeas ℝ ℝ (D.supportedSigma A) 2 P).comap L.toLinearMap
  have hM : IsClosed (M : Set (SymmetricPower (TemporalNoise.supported (H := H) A) n)) :=
    (isClosed_aestronglyMeasurable (D.supportedSigma_le A)).preimage L.continuous
  have hSpan : Submodule.span ℝ (Set.range
      (PAM.WienerDiagonalTensor.diagonal (TemporalNoise.supported (H := H) A) n)) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    change I n (HilbertTensorTransport.symmetricMap J n
      (PAM.WienerDiagonalTensor.diagonal (TemporalNoise.supported (H := H) A) n h)) ∈
        lpMeas ℝ ℝ (D.supportedSigma A) 2 P
    rw [symmetricMap_diagonal]
    exact integral_diagonal_mem D basis A n h
  have htop : (⊤ : Submodule ℝ
      (SymmetricPower (TemporalNoise.supported (H := H) A) n)) ≤ M := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top.mp
      (DeterministicPolarization.diagonal_span_dense (V := TemporalNoise.supported (H := H) A) n)]
    exact Submodule.topologicalClosure_minimal _ hSpan hM
  exact htop (Submodule.mem_top)

/-- The completed supported Wiener integral takes values in its original sigma subspace. -/
def integral (A : Set ℝ) (n : ℕ) :
    SymmetricPower (TemporalNoise.supported (H := H) A) n →L[ℝ]
      lpMeas ℝ ℝ (D.supportedSigma A) 2 P :=
  ((I n).comp (HilbertTensorTransport.symmetricMap
    (TemporalNoise.supported (H := H) A).subtypeₗᵢ n).toContinuousLinearMap).codRestrict _
      (fun f ↦ integral_supported_mem D basis A n f)

theorem integral_apply_val (A : Set ℝ) (n : ℕ)
    (f : SymmetricPower (TemporalNoise.supported (H := H) A) n) :
    (integral D basis A n f).val = I n (HilbertTensorTransport.symmetricMap
      (TemporalNoise.supported (H := H) A).subtypeₗᵢ n f) := rfl
end BCCK.SupportedWienerSigma
