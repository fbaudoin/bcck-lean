module
public import BCCK.WienerWindowShift
public import BCCK.WienerIsometryTransport

/-! # Actual interval-shifted Wiener coefficients in the original support sigma subspace -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 900000
namespace BCCK.ShiftedWienerSupport
open PAM.OrderedWienerTensor

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "V" => TemporalNoise.Space H
local notation "I" => HilbertWienerTransport.integral D basis
local notation "E" => TemporalExtension.shift (H := H)
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "F" => TemporalTensorRealization.equivalence H
local notation "J" => fun (A : Set ℝ) ↦ Submodule.subtypeₗᵢ (TemporalNoise.supported (H := H) A)
local notation "M" => fun (a T : ℝ) ↦ lpMeas ℝ ℝ (D.supportedSigma (Ioo a (a+T))) 2 P
local notation "Ishift" => fun a ha ↦ HilbertWienerTransport.integral (IsonormalTimeTransport.data D (E a ha)) basis

/-- The coefficient under shifted noise is in the literal original sigma subspace for that window. -/
theorem shifted_mem (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (n : ℕ) (u : SymmetricPower V n)
    (hu : ∀ᵐ t ∂TM n, t ∉ TemporalWindowTensor.window (Ioo 0 T) n → F n u.val t = 0) :
    Ishift a ha n u ∈ M a T := by
  obtain ⟨f,hf⟩ := WienerWindowShift.exists_shifted_symmetric a ha T n u hu
  rw [WienerIsometryTransport.integral D basis (E a ha) n, ← hf]
  exact SupportedWienerSigma.integral_supported_mem D basis (Ioo a (a+T)) n f

/-- The exact shifted integrals of two symmetric tensors with disjoint windows multiply on Ω. -/
theorem shifted_product_ae (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (S T : ℝ)
    (hd : Disjoint (Ioo a (a+S)) (Ioo b (b+T))) (n m : ℕ)
    (u : SymmetricPower V n) (v : SymmetricPower V m)
    (hu : ∀ᵐ t ∂TM n, t ∉ TemporalWindowTensor.window (Ioo 0 S) n → F n u.val t = 0)
    (hv : ∀ᵐ t ∂TM m, t ∉ TemporalWindowTensor.window (Ioo 0 T) m → F m v.val t = 0) :
    I (n+m) (HilbertSymmetrization.projection V (n+m) (CompletedTensorAppend.append V n m
      (HilbertTensorTransport.symmetricMap (E a ha) n u).val
      (HilbertTensorTransport.symmetricMap (E b hb) m v).val)) =ᵐ[P]
    (fun ω ↦ Ishift a ha n u ω * Ishift b hb m v ω) := by
  obtain ⟨f,hf⟩ := WienerWindowShift.exists_shifted_symmetric a ha S n u hu
  obtain ⟨g,hg⟩ := WienerWindowShift.exists_shifted_symmetric b hb T m v hv
  rw [WienerIsometryTransport.integral D basis (E a ha) n,
    WienerIsometryTransport.integral D basis (E b hb) m, ← hf, ← hg]
  exact WienerSupportedProduct.integral_ae D basis measurableSet_Ioo measurableSet_Ioo hd n m f g

omit [CompleteSpace H] [P.IsComplete] in
/-- The complete original shifted sum belongs to the same interval subspace. -/
theorem sum_mem (a T : ℝ) (f : ℕ → Lp ℝ 2 P) (u : Lp ℝ 2 P)
    (hf : ∀ n, f n ∈ M a T) (hs : HasSum f u) : u ∈ M a T := by
  have hc : IsClosed (M a T : Set (Lp ℝ 2 P)) :=
    isClosed_aestronglyMeasurable (D.supportedSigma_le _)
  exact hc.mem_of_tendsto hs (Filter.Eventually.of_forall (fun s ↦ Submodule.sum_mem _ fun n _ ↦ hf n))
end BCCK.ShiftedWienerSupport
