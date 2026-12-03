module

public import BCCK.WhiteHeatChainEnergy
public import BCCK.WhiteProductNoise
public import BCCK.HilbertTensorTransport

/-! # Actual original white heat-chaos kernels in the source Hilbert tensor powers

The literal ordered kernel is proved product-L² by heat energy induction.
Finite original-measure-preserving symmetrization gives the literal source
kernel, then the genuine onto tensor realization constructs its original tensor.
-/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.WhiteHeatKernelMembership
open WhiteHeatChainRecursion PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)
local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- The literal source ordered scalar kernel on the unchanged original time-space tuple. -/
def ordered (n : ℕ) (T : ℝ) (x : X) (w : Fin (n + 1) → ℝ × X) : ℝ :=
  HeatChaosKernel.ordered p initial β n (fun i ↦ (w i).1) (fun i ↦ (w i).2) T x

/-- The literal source factorial-normalized scalar heat-chaos kernel. -/
def kernel (n : ℕ) (T : ℝ) (x : X) (w : Fin (n + 1) → ℝ × X) : ℝ :=
  HeatChaosKernel.kernel p initial β n (fun i ↦ (w i).1) (fun i ↦ (w i).2) T x

variable (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hi : Measurable (Function.uncurry initial))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
  (hinit : ∀ t > 0, ∀ x, initial t x ^ 2 ≤ B)
include hp hi hsym hCK hu hr hC hρ hB hinit

/-- Actual source ordered heat-chain membership, proved from its original analytic energy. -/
theorem memLp_ordered (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    MemLp (ordered p initial β n T x) 2 (P (n + 1)) := by
  have h := WhiteHeatChainEnergy.memLp_chain μ p initial β hp hi hsym hCK r C hu hr hC
    ρ B hρ hB hinit (n + 1) T hT x
  have he : (fun w ↦ chain p initial β (n + 1) w T x) = ordered p initial β n T x :=
    funext (fun w ↦ chain_eq_ordered p initial β n w T x)
  rw [he] at h
  exact h

/-- The literal original finite symmetrization has genuine original product-L² membership. -/
theorem memLp_kernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    MemLp (kernel p initial β n T x) 2 (P (n + 1)) := by
  classical
  have ho := memLp_ordered μ p initial β hp hi hsym hCK r C hu hr hC ρ B hρ hB hinit n T hT x
  have hm (q : Equiv.Perm (Fin (n + 1))) :
      MemLp (fun w ↦ ordered p initial β n T x (w ∘ q)) 2 (P (n + 1)) := by
    have h := ho.comp_measurePreserving
      (FiniteProductL2Tensor.measurePreserving_permutation (WhiteHeatChainMeasure.base μ) q.symm)
    change MemLp (ordered p initial β n T x ∘ FiniteProductL2Tensor.coordinatePermutation q.symm)
      2 (P (n + 1)) at h
    have he : (ordered p initial β n T x ∘ FiniteProductL2Tensor.coordinatePermutation q.symm) =
        (fun w ↦ ordered p initial β n T x (w ∘ q)) := by
      funext w
      rw [Function.comp_apply, FiniteProductL2Tensor.coordinatePermutation_apply, Equiv.symm_symm]
    rw [he] at h
    exact h
  have hs := memLp_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))
    (fun q _ ↦ hm q)
  have h := hs.const_mul ((n + 1).factorial : ℝ)⁻¹
  have he : (fun w ↦ ((n + 1).factorial : ℝ)⁻¹ *
      ∑ q : Equiv.Perm (Fin (n + 1)), ordered p initial β n T x (w ∘ q)) =
        kernel p initial β n T x := by
    funext w
    rfl
  rw [he] at h
  exact h

end BCCK.WhiteHeatKernelMembership
