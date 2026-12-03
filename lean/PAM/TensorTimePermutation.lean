module

public import PAM.TensorTimePowerSurjective
public import PAM.OrderedWienerSymmetric

/-!
# Literal permutation action on tensor-valued product-time L²

Permuting deterministic time-space tensor slots is exactly simultaneous
permutation of spatial tensor slots and inverse permutation of time arguments.
This is proved on pure tensors and extended by continuity to the full Hilbert
power. The normalized average consequently has its literal representative.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.TensorTimePermutation

/-- The inverse coordinate action on actual time tuples. -/
def timePerm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Fin n → ℝ≥0) ≃ᵐ (Fin n → ℝ≥0) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ≥0) p

/-- Coordinate permutation preserves the original product of Lebesgue time measures. -/
theorem measurePreserving_timePerm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (timePerm p) (TensorTimePower.timePi n) (TensorTimePower.timePi n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n ↦ HilbertStepEnergy.timeMeasure) p

/-- The actual measurable equivalence uses the inverse slot permutation. -/
theorem timePerm_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Fin n → ℝ≥0) :
    timePerm p s = s ∘ p.symm := by
  funext i
  change (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ≥0) p s) i = _
  simp [Equiv.piCongrLeft_apply]

universe u
variable (S : Type u) [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Simultaneous time and spatial slot action in actual product-time L². -/
def permute {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n) →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n) :=
  (TensorCompletion.mapLp (TensorTimePower.timePi n)
    (OrderedWienerTensor.permute S p)).comp
      (Lp.compMeasurePreservingₗᵢ ℝ (timePerm p) (measurePreserving_timePerm p))

/-- The product-time action has its literal simultaneous coordinate representative. -/
theorem permute_ae_eq {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n)) :
    permute S p f =ᵐ[TensorTimePower.timePi n]
      (fun s ↦ OrderedWienerTensor.permute S p (f (s ∘ p.symm))) := by
  filter_upwards [TensorCompletion.mapLp_ae_eq (TensorTimePower.timePi n)
      (OrderedWienerTensor.permute S p)
      (Lp.compMeasurePreserving (timePerm p) (measurePreserving_timePerm p) f),
    Lp.coeFn_compMeasurePreserving f (measurePreserving_timePerm p)] with s hs ht
  exact hs.trans (congrArg (OrderedWienerTensor.permute S p)
    (ht.trans (congrArg f (timePerm_apply p s))))

/-- The tensor-time realization intertwines slot permutation on every pure tensor. -/
theorem realize_permute_pure {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin n → TensorTimePower.TimeSpace S) :
    TensorTimePower.realize S n
        (OrderedWienerTensor.permute (TensorTimePower.TimeSpace S) p
          (OrderedWienerTensor.pureHilbert (TensorTimePower.TimeSpace S) h)) =
      permute S p
        (TensorTimePower.realize S n
          (OrderedWienerTensor.pureHilbert (TensorTimePower.TimeSpace S) h)) := by
  rw [OrderedWienerTensor.permute_pureHilbert]
  apply Lp.ext
  filter_upwards [TensorTimePower.realize_pure_ae_eq S n (h ∘ p),
    permute_ae_eq S p
      (TensorTimePower.realize S n
        (OrderedWienerTensor.pureHilbert (TensorTimePower.TimeSpace S) h)),
    (measurePreserving_timePerm p).quasiMeasurePreserving.ae_eq_comp
      (TensorTimePower.realize_pure_ae_eq S n h)] with s hs hp ht
  simp only [Function.comp_apply, timePerm_apply] at ht
  rw [hs, hp, ht, OrderedWienerTensor.permute_pureHilbert]
  congr 1
  funext i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The actual deterministic realization intertwines permutations on the whole
Hilbert power; the identity follows from pure-tensor density, not a premise. -/
theorem realize_permute {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : OrderedWienerTensor.HilbertPower (TensorTimePower.TimeSpace S) n) :
    TensorTimePower.realize S n
        (OrderedWienerTensor.permute (TensorTimePower.TimeSpace S) p h) =
      permute S p (TensorTimePower.realize S n h) := by
  have he := OrderedWienerTensor.continuousLinearMap_ext_pure (TensorTimePower.TimeSpace S)
    ((TensorTimePower.realize S n).toContinuousLinearMap.comp
      (OrderedWienerTensor.permute (TensorTimePower.TimeSpace S) p).toContinuousLinearMap)
    ((permute S p).toContinuousLinearMap.comp
      (TensorTimePower.realize S n).toContinuousLinearMap)
    (realize_permute_pure S p)
  exact congrArg (fun L ↦ L h) he

/-- Every permuted completed tensor has the literal time/spatial representative. -/
theorem realize_permute_ae_eq {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : OrderedWienerTensor.HilbertPower (TensorTimePower.TimeSpace S) n) :
    TensorTimePower.realize S n
        (OrderedWienerTensor.permute (TensorTimePower.TimeSpace S) p h)
      =ᵐ[TensorTimePower.timePi n]
        (fun s ↦ OrderedWienerTensor.permute S p
          (TensorTimePower.realize S n h (s ∘ p.symm))) := by
  rw [realize_permute]
  exact permute_ae_eq S p _

/-- The literal product-time symmetrization with the original `1/n!` coefficient. -/
def average (n : ℕ) :
    Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n) →L[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n) :=
  (Nat.factorial n : ℝ)⁻¹ •
    ∑ p : Equiv.Perm (Fin n), (permute S p).toContinuousLinearMap

/-- Tensor-time realization commutes with the original normalized symmetric average. -/
theorem realize_average (n : ℕ)
    (h : OrderedWienerTensor.HilbertPower (TensorTimePower.TimeSpace S) n) :
    TensorTimePower.realize S n
        (OrderedWienerTensor.average (TensorTimePower.TimeSpace S) n h) =
      average S n (TensorTimePower.realize S n h) := by
  simp only [OrderedWienerTensor.average, average, smul_apply,
    sum_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_smul, map_sum, realize_permute]

/-- The normalized average has its actual finite permutation-sum representative
on the full product-time domain, including order zero. -/
theorem average_ae_eq (n : ℕ)
    (f : Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n)) :
    average S n f =ᵐ[TensorTimePower.timePi n]
      (fun s ↦ (Nat.factorial n : ℝ)⁻¹ •
        ∑ p : Equiv.Perm (Fin n),
          OrderedWienerTensor.permute S p (f (s ∘ p.symm))) := by
  classical
  simp only [average, smul_apply, sum_apply, LinearIsometry.coe_toContinuousLinearMap]
  filter_upwards [Lp.coeFn_smul (Nat.factorial n : ℝ)⁻¹
      (∑ p : Equiv.Perm (Fin n), permute S p f),
    Lp.coeFn_finsetSum Finset.univ (fun p : Equiv.Perm (Fin n) ↦ permute S p f),
    ae_all_iff.mpr (fun p : Equiv.Perm (Fin n) ↦ permute_ae_eq S p f)]
    with s hs ht hp
  simp only [Pi.smul_apply, Finset.sum_apply] at hs ht
  rw [hs, ht]
  congr 1
  exact Finset.sum_congr rfl (fun p _ ↦ hp p)

/-- Every symmetrized completed tensor has the literal normalized representative
obtained by permuting both time arguments and spatial tensor slots. -/
theorem realize_average_ae_eq (n : ℕ)
    (h : OrderedWienerTensor.HilbertPower (TensorTimePower.TimeSpace S) n) :
    TensorTimePower.realize S n
        (OrderedWienerTensor.average (TensorTimePower.TimeSpace S) n h)
      =ᵐ[TensorTimePower.timePi n]
        (fun s ↦ (Nat.factorial n : ℝ)⁻¹ •
          ∑ p : Equiv.Perm (Fin n), OrderedWienerTensor.permute S p
            (TensorTimePower.realize S n h (s ∘ p.symm))) := by
  rw [realize_average]
  exact average_ae_eq S n _

end PAM.TensorTimePermutation
