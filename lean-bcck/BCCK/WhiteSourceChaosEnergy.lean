module
public import BCCK.WhiteChronologicalEnergy
public import BCCK.WhiteHeatDamping

/-! # Exact factorial-normalized original white source heat-kernel energy

The literal original ordered heat tensor has proved physical chronological
support. Its actual source symmetrization therefore retains exactly the
factorial-normalized energy of that ordered kernel, with no stochastic
recursion or abstract ordered-range premise.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.WhiteSourceChaosEnergy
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
local notation "O" => WhiteHeatKernelSource.orderedTensor μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "K" => WhiteHeatKernelSource.kernelTensor μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "v₀" => HeatInitialProfile.value μ p u₀
local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- Actual source ordered heat tensors have genuine physical chronological support. -/
theorem ordered_supported (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    O n t ht x ∈ WhiteTensorChronology.supported μ (n + 1) := by
  apply (WhiteTensorChronology.mem_supported_iff μ (n + 1) _).mpr
  filter_upwards [WhiteHeatKernelSource.orderedTensor_ae μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb n t ht x] with w hw hnot
  rw [hw]
  change HeatChaosKernel.ordered p v₀ β n (fun i ↦ (w i).1) (fun i ↦ (w i).2) t x = 0
  have hc : ¬ HeatChaosKernel.chronological (fun i ↦ (w i).1) t := fun h ↦ hnot h.1
  exact ite_eq_right hc

/-- Exact factorial normalization of the actual literal source symmetric white heat kernel. -/
theorem factorial_norm_kernel_sq (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    ((n + 1).factorial : ℝ) * ‖(K n t ht x).val‖ ^ 2 = ‖O n t ht x‖ ^ 2 := by
  rw [WhiteTensorAveraging.Source.kernel_eq_average_ordered]
  exact WhiteChronologicalEnergy.factorial_norm_average_sq μ (n + 1) _
    (ordered_supported μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb n t ht x)

/-- The actual ordered tensor norm is its ORIGINAL literal squared scalar chain integral. -/
theorem norm_ordered_sq (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    ‖O n t ht x‖ ^ 2 =
      ∫ w, WhiteHeatChainRecursion.chain p v₀ β (n + 1) w t x ^ 2 ∂P (n + 1) := by
  rw [WhiteHeatKernelSource.orderedTensor, WhiteHeatTensor.norm_ofMemLp_sq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w ↦ congrArg (fun z : ℝ ↦ z ^ 2)
    (WhiteHeatChainRecursion.chain_eq_ordered p v₀ β n w t x).symm)

/-- Actual source factorial energy is bounded geometrically using original essential initial norm. -/
theorem energy_le (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    ((n + 1).factorial : ℝ) * ‖(K n t ht x).val‖ ^ 2 ≤
      (lpNorm u₀ ∞ μ) ^ 2 * (β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ) ^ (n + 1) *
        Real.exp (ρ * t) := by
  rw [factorial_norm_kernel_sq, norm_ordered_sq]
  have hi := (WhiteHeatChainEnergy.memLp_chain μ p v₀ β hp
    (HeatInitialProfile.measurable_value μ p hp u₀ h₀) hsym hCK r C hu hr hC
    ρ ((lpNorm u₀ ∞ μ) ^ 2) hρ (sq_nonneg _)
    (HeatInitialProfile.square_value_le μ p hn hmass u₀ hb) (n + 1) t ht x).integrable_sq
  have he := WhiteHeatChainEnergy.energy_le μ p v₀ β hp
    (HeatInitialProfile.measurable_value μ p hp u₀ h₀) hsym hCK r C hu hr hC
    ρ ((lpNorm u₀ ∞ μ) ^ 2) hρ (sq_nonneg _)
    (HeatInitialProfile.square_value_le μ p hn hmass u₀ hb) (n + 1) t ht x
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))] at he
  have hκ : 0 ≤ β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ :=
    mul_nonneg (sq_nonneg β) (WhiteHeatChainEnergy.lagConstant_nonneg r C ρ hr hC hρ)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg (sq_nonneg _) (pow_nonneg hκ _)) (Real.exp_pos _).le)).mp he

end BCCK.WhiteSourceChaosEnergy
