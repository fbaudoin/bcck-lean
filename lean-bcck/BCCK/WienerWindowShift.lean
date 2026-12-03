module
public import BCCK.TemporalWindowTensor
public import BCCK.TemporalExtension
public import BCCK.WienerSupportedProduct

/-! # Exact transport of full completed supported tensors to the original shifted interval -/

@[expose] public section
open Set MeasureTheory UniformSpace Filter
open scoped TensorProduct
noncomputable section
namespace BCCK.WienerWindowShift
open PAM.OrderedWienerTensor

universe u
variable {E F G : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Genuine completed transport respects composition of the actual slotwise isometries. -/
theorem completedMap_comp (J : E →ₗᵢ[ℝ] F) (K : F →ₗᵢ[ℝ] G) (n : ℕ)
    (x : HilbertPower E n) :
    HilbertTensorTransport.completedMap (K.comp J) n x =
      HilbertTensorTransport.completedMap K n (HilbertTensorTransport.completedMap J n x) := by
  have h := continuousLinearMap_ext_pure E
    (HilbertTensorTransport.completedMap (K.comp J) n).toContinuousLinearMap
    ((HilbertTensorTransport.completedMap K n).toContinuousLinearMap.comp
      (HilbertTensorTransport.completedMap J n).toContinuousLinearMap) (fun tape ↦ by
    simp only [LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.comp_apply,
      HilbertTensorTransport.completedMap_pure]
    rfl)
  exact congrArg (fun map ↦ map x) h

/-- Composition continues to hold on the actual symmetric subspaces. -/
theorem symmetricMap_comp (J : E →ₗᵢ[ℝ] F) (K : F →ₗᵢ[ℝ] G) (n : ℕ)
    (x : SymmetricPower E n) :
    HilbertTensorTransport.symmetricMap (K.comp J) n x =
      HilbertTensorTransport.symmetricMap K n (HilbertTensorTransport.symmetricMap J n x) :=
  Subtype.ext (completedMap_comp J K n x.val)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "V" => TemporalNoise.Space H
local notation "S" => fun (A : Set ℝ) ↦ TemporalNoise.supported (H := H) A
local notation "J" => fun (A : Set ℝ) ↦ Submodule.subtypeₗᵢ (S A)

/-- The literal original time shift with its genuine supported domain and codomain. -/
def shift (a : ℝ) (ha : 0 ≤ a) (T : ℝ) : S (Ioo 0 T) →ₗᵢ[ℝ] S (Ioo a (a+T)) where
  toFun f := ⟨TemporalExtension.shift a ha f,
    TemporalExtension.shift_supported (H := H) a ha T (f : V) f.property⟩
  map_add' f g := Subtype.ext ((TemporalExtension.shift a ha).map_add f.val g.val)
  map_smul' c f := Subtype.ext ((TemporalExtension.shift a ha).map_smul c f.val)
  norm_map' f := (TemporalExtension.shift a ha).norm_map f.val

theorem shift_comp (a : ℝ) (ha : 0 ≤ a) (T : ℝ) :
    (J (Ioo a (a+T))).comp (shift (H := H) a ha T) =
      (TemporalExtension.shift a ha).comp (J (Ioo 0 T)) := by
  apply LinearIsometry.ext
  intro f
  change TemporalExtension.shift (H := H) a ha f.val = TemporalExtension.shift (H := H) a ha f.val
  rfl

/-- Actual full window support gives genuine supported symmetric membership after interval shift. -/
theorem exists_shifted_symmetric (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (n : ℕ)
    (f : SymmetricPower V n)
    (h : ∀ᵐ t ∂PositiveTimePiL2Equivalence.realMeasure n,
      t ∉ TemporalWindowTensor.window (Ioo 0 T) n → TemporalTensorRealization.equivalence H n f.val t = 0) :
    ∃ g : SymmetricPower (S (Ioo a (a+T))) n,
      HilbertTensorTransport.symmetricMap (J (Ioo a (a+T))) n g =
        HilbertTensorTransport.symmetricMap (TemporalExtension.shift a ha) n f := by
  obtain ⟨g,hg⟩ := TemporalWindowTensor.exists_symmetric H (Ioo 0 T) measurableSet_Ioo n f h
  refine ⟨HilbertTensorTransport.symmetricMap (shift (H := H) a ha T) n g,?_⟩
  rw [← symmetricMap_comp, shift_comp, symmetricMap_comp, hg]
end BCCK.WienerWindowShift
