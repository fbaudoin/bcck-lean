module

public import BCCK.WhiteHeatTensor

/-! # Literal source white heat-chaos tensors for an original L∞ initial profile

The initial bound is the original essential norm of the supplied measurable
representative. Actual heat evolution supplies the required all-point bound
only at positive times; no all-point input bound or finite volume is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.WhiteHeatKernelSource
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
local notation "v₀" => HeatInitialProfile.value μ p u₀
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "T" => WhiteNoiseSpace.Space μ

include hp hn hmass hsym hCK hu hr hC h₀ hb
/-- Actual source ordered scalar heat-chain membership with the original essential initial norm. -/
theorem memLp_ordered (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    MemLp (WhiteHeatKernelMembership.ordered p v₀ β n t x) 2 (P (n + 1)) :=
  WhiteHeatKernelMembership.memLp_ordered μ p v₀ β hp (HeatInitialProfile.measurable_value μ p hp u₀ h₀)
    hsym hCK r C hu hr hC 1 ((lpNorm u₀ ∞ μ) ^ 2) zero_lt_one (sq_nonneg _)
    (HeatInitialProfile.square_value_le μ p hn hmass u₀ hb) n t ht x

/-- Actual source factorial-normalized scalar heat-chaos kernel is genuinely product-L². -/
theorem memLp_kernel (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    MemLp (WhiteHeatKernelMembership.kernel p v₀ β n t x) 2 (P (n + 1)) :=
  WhiteHeatKernelMembership.memLp_kernel μ p v₀ β hp (HeatInitialProfile.measurable_value μ p hp u₀ h₀)
    hsym hCK r C hu hr hC 1 ((lpNorm u₀ ∞ μ) ^ 2) zero_lt_one (sq_nonneg _)
    (HeatInitialProfile.square_value_le μ p hn hmass u₀ hb) n t ht x

/-- The actual original ordered tensor is constructed from the proved literal scalar membership. -/
def orderedTensor (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) : HilbertPower T (n + 1) :=
  WhiteHeatTensor.ofMemLp μ (n + 1) (WhiteHeatKernelMembership.ordered p v₀ β n t x)
    (memLp_ordered μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb n t ht x)

/-- Actual original source symmetric tensor, retaining the literal beta^k/k! heat-chain kernel. -/
def kernelTensor (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) : SymmetricPower T (n + 1) :=
  ⟨WhiteHeatTensor.ofMemLp μ (n + 1) (WhiteHeatKernelMembership.kernel p v₀ β n t x)
    (memLp_kernel μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb n t ht x), by
      apply WhiteHeatTensor.symmetric_ofMemLp
      intro q w
      change HeatChaosKernel.kernel p v₀ β n ((fun i ↦ (w i).1) ∘ q)
        ((fun i ↦ (w i).2) ∘ q) t x = HeatChaosKernel.kernel p v₀ β n
          (fun i ↦ (w i).1) (fun i ↦ (w i).2) t x
      exact HeatChaosKernel.kernel_permutation p v₀ β n (fun i ↦ (w i).1) (fun i ↦ (w i).2) t x q⟩

/-- The original source tensor has exactly the original ordered scalar representative. -/
theorem orderedTensor_ae (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    WhiteHeatTensor.equivalence μ (n + 1)
      (orderedTensor μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb n t ht x) =ᵐ[P (n + 1)]
        WhiteHeatKernelMembership.ordered p v₀ β n t x :=
  WhiteHeatTensor.ofMemLp_ae μ _ _ _

/-- The constructed source symmetric tensor realizes the literal original scalar f_k. -/
theorem kernelTensor_ae (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    WhiteHeatTensor.equivalence μ (n + 1)
      (kernelTensor μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb n t ht x).val =ᵐ[P (n + 1)]
        WhiteHeatKernelMembership.kernel p v₀ β n t x :=
  WhiteHeatTensor.ofMemLp_ae μ _ _ _

/-- Its original Hilbert tensor norm is the literal original scalar f_k squared integral. -/
theorem norm_kernelTensor_sq (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    ‖(kernelTensor μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb n t ht x).val‖ ^ 2 =
      ∫ w, WhiteHeatKernelMembership.kernel p v₀ β n t x w ^ 2 ∂P (n + 1) :=
  WhiteHeatTensor.norm_ofMemLp_sq μ _ _ _

end BCCK.WhiteHeatKernelSource
