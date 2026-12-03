module
public import BCCK.CompletedTensorAppend
public import BCCK.DeterministicPolarization
public import BCCK.GivenWickPackedProduct
public import BCCK.IndependentLpSubspaces
public import BCCK.SupportedWienerSigma

/-! # Exact Wiener product on the original disjoint temporal supports

The continuous bilinear product and continuous packed integral agree on each
pair of repeated diagonals. Deterministic diagonal density extends the equality
on both full completed symmetric powers. The result includes degree zero and
uses the original sample probability law.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set UniformSpace
open scoped ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WienerSupportedProduct
open PAM.OrderedWienerTensor

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [m₀ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
local notation "T" => TemporalNoise.Space H
local notation "U" => TemporalNoise.supported (H := H) A
local notation "V" => TemporalNoise.supported (H := H) B
local notation "I" => HilbertWienerTransport.integral D basis
local notation "J" => fun M n ↦ HilbertTensorTransport.symmetricMap (Submodule.subtypeₗᵢ M) n
local notation "Dg" => PAM.WienerDiagonalTensor.diagonal
local notation "L" => Lp ℝ 2 P

omit D basis [CompleteSpace H] [P.IsComplete] m₀ in
/-- A continuous bilinear identity on both diagonal families extends to both full powers. -/
theorem bilinear_eq_of_dense_diagonals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n m : ℕ) (f g : SymmetricPower U n →L[ℝ] SymmetricPower V m →L[ℝ] E)
    (h : ∀ u : U, ∀ v : V, f (Dg U n u) (Dg V m v) = g (Dg U n u) (Dg V m v)) : f = g := by
  apply ContinuousLinearMap.ext_on (DeterministicPolarization.diagonal_span_dense n)
  rintro _ ⟨u,rfl⟩
  apply ContinuousLinearMap.ext_on (DeterministicPolarization.diagonal_span_dense m)
  rintro _ ⟨v,rfl⟩
  exact h u v

/-- The packed completed product followed by actual symmetrization and original integration. -/
def packed (n m : ℕ) : SymmetricPower U n →L[ℝ] SymmetricPower V m →L[ℝ] L :=
  let append := (CompletedTensorAppend.bilinear T n m).bilinearComp
    ((Submodule.subtypeL _).comp ((J U n).toContinuousLinearMap))
    ((Submodule.subtypeL _).comp ((J V m).toContinuousLinearMap))
  ((ContinuousLinearMap.compL ℝ _ _ _)
    ((I (n+m)).comp (HilbertSymmetrization.projection T (n+m)))).comp append

theorem packed_apply (n m : ℕ) (u : SymmetricPower U n) (v : SymmetricPower V m) :
    packed D basis n m u v = I (n+m) (HilbertSymmetrization.projection T (n+m)
      (CompletedTensorAppend.append T n m (J U n u).val (J V m v).val)) := rfl

include hA hB hd in
/-- Two actual supported finite Wiener integrals multiply to their packed symmetric integral. -/
theorem packed_eq_product (n m : ℕ) :
    packed D basis n m =
      (IndependentLpSubspaces.continuousBilinear P (D.supportedSigma A) (D.supportedSigma B)
        (letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure;
          OriginalIntervalIndependence.independent_supportedSigma D hA hB hd)).bilinearComp
            (SupportedWienerSigma.integral D basis A n)
            (SupportedWienerSigma.integral D basis B m) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let f := SupportedWienerSigma.integral D basis A n
  let g := SupportedWienerSigma.integral D basis B m
  apply bilinear_eq_of_dense_diagonals n m
  intro u v
  simp only [packed_apply D basis n m,
    SupportedWienerSigma.symmetricMap_diagonal (Submodule.subtypeₗᵢ U) n u,
    SupportedWienerSigma.symmetricMap_diagonal (Submodule.subtypeₗᵢ V) m v,
    PAM.WienerDiagonalTensor.val_diagonal,ContinuousLinearMap.bilinearComp_apply]
  change I (n+m) (HilbertSymmetrization.projection T (n+m)
    (CompletedTensorAppend.append T n m (pureHilbert T (fun _ : Fin n ↦ (u : T)))
      (pureHilbert T (fun _ : Fin m ↦ (v : T))))) =
    IndependentLpSubspaces.product P (D.supportedSigma A) (D.supportedSigma B)
      (OriginalIntervalIndependence.independent_supportedSigma D hA hB hd)
      (f (Dg U n u)) (g (Dg V m v))
  rw [CompletedTensorAppend.append_pure]
  apply Lp.ext
  have ho := TemporalNoise.inner_eq_zero_of_disjoint hA hB hd (u : T) (v : T) u.property v.property
  have hp := IndependentLpSubspaces.product_ae P (D.supportedSigma A) (D.supportedSigma B)
      (OriginalIntervalIndependence.independent_supportedSigma D hA hB hd)
      (f (Dg U n u)) (g (Dg V m v))
  rw [SupportedWienerSigma.integral_apply_val D basis A n,
    SupportedWienerSigma.integral_apply_val D basis B m,
    SupportedWienerSigma.symmetricMap_diagonal (Submodule.subtypeₗᵢ U) n u,
    SupportedWienerSigma.symmetricMap_diagonal (Submodule.subtypeₗᵢ V) m v] at hp
  exact (GivenWickPackedProduct.packed_integral_ae D basis u v ho n m).trans hp.symm

include hA hB hd in
/-- Actual supported symmetric tensors satisfy the original sample product formula. -/
theorem integral_ae (n m : ℕ) (u : SymmetricPower U n) (v : SymmetricPower V m) :
    I (n+m) (HilbertSymmetrization.projection T (n+m)
      (CompletedTensorAppend.append T n m (J U n u).val (J V m v).val)) =ᵐ[P]
    (fun ω ↦ I n (J U n u) ω * I m (J V m v) ω) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have he := congrArg (fun (op : SymmetricPower U n →L[ℝ] SymmetricPower V m →L[ℝ] L) ↦ op u v)
    (packed_eq_product D basis hA hB hd n m)
  simp only [packed_apply,ContinuousLinearMap.bilinearComp_apply] at he
  rw [he]
  exact IndependentLpSubspaces.product_ae P (D.supportedSigma A) (D.supportedSigma B)
    (OriginalIntervalIndependence.independent_supportedSigma D hA hB hd)
    (SupportedWienerSigma.integral D basis A n u) (SupportedWienerSigma.integral D basis B m v)

end BCCK.WienerSupportedProduct
