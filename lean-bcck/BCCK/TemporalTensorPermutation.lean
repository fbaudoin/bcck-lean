module

public import BCCK.TemporalTensorRealization

/-! # Actual completed temporal slot permutations

The genuine real positive-time realization intertwines every completed
temporal tensor permutation with original measure-preserving time pullback
and the actual spatial tensor permutation. The proof starts with literal pure
representatives and extends by genuine completed tensor density.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.TemporalTensorPermutation
open PAM.OrderedWienerTensor
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "E" => TemporalTensorRealization.equivalence H

def action {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Lp (HilbertPower H n) 2 (TM n) →ₗᵢ[ℝ] Lp (HilbertPower H n) 2 (TM n) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (FiniteProductL2Tensor.coordinatePermutation p)
    (FiniteProductL2Tensor.measurePreserving_permutation TemporalNoise.timeMeasure p)).comp
    (PAM.TensorCompletion.mapLp (TM n) (permute H p))

theorem action_ae {n : ℕ} (p : Equiv.Perm (Fin n)) (g : Lp (HilbertPower H n) 2 (TM n)) :
    action H p g =ᵐ[TM n]
      (fun s ↦ permute H p (g (FiniteProductL2Tensor.coordinatePermutation p s))) := by
  have ht := (FiniteProductL2Tensor.measurePreserving_permutation
    TemporalNoise.timeMeasure p).quasiMeasurePreserving.ae_eq_comp
      (PAM.TensorCompletion.mapLp_ae_eq (TM n) (permute H p) g)
  filter_upwards [Lp.coeFn_compMeasurePreserving
    (PAM.TensorCompletion.mapLp (TM n) (permute H p) g)
    (FiniteProductL2Tensor.measurePreserving_permutation TemporalNoise.timeMeasure p), ht]
    with s hs ht
  exact hs.trans ht

theorem equiv_permute_pure {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : Fin n → TemporalNoise.Space H) :
    E n (permute (TemporalNoise.Space H) p (pureHilbert (TemporalNoise.Space H) f)) =
      action H p (E n (pureHilbert (TemporalNoise.Space H) f)) := by
  rw [permute_pureHilbert]
  apply Lp.ext
  have ht := (FiniteProductL2Tensor.measurePreserving_permutation
    TemporalNoise.timeMeasure p).quasiMeasurePreserving.ae_eq_comp
      (TemporalTensorRealization.equivalence_pure_ae H n f)
  filter_upwards [TemporalTensorRealization.equivalence_pure_ae H n (f ∘ p),
    action_ae H p (E n (pureHilbert (TemporalNoise.Space H) f)), ht] with s hs ha ht
  simp only [Function.comp_apply] at ht
  rw [hs, ha, ht, permute_pureHilbert]
  congr 1
  funext i
  simp only [Function.comp_apply, FiniteProductL2Tensor.coordinatePermutation_apply,
    Equiv.symm_apply_apply]

theorem equiv_permute {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : HilbertPower (TemporalNoise.Space H) n) :
    E n (permute (TemporalNoise.Space H) p f) = action H p (E n f) := by
  have he := continuousLinearMap_ext_pure (TemporalNoise.Space H)
    ((E n).toLinearIsometry.toContinuousLinearMap.comp
      (permute (TemporalNoise.Space H) p).toContinuousLinearMap)
    ((action H p).toContinuousLinearMap.comp (E n).toLinearIsometry.toContinuousLinearMap)
    (equiv_permute_pure H p)
  exact congrArg (fun L ↦ L f) he

end BCCK.TemporalTensorPermutation
