module
public import BCCK.WhitePhysicalTensorRows
public import BCCK.WhitePhysicalRowSections
public import BCCK.WhiteSourceChaosEnergy
/-! # Actual original white heat-chain chronological rows

The proved physically supported original ordered heat tensor gives an actual
original chronological kernel. The complete row diagram and original product
Fubini recover its literal last heat factor and prior chain on almost every
positive real-time section. The corresponding constructed predictable row has
exactly the original source multiple integral. Identifying its randomized
spatial representative with the physical stochastic convolution remains a
separate step.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
namespace BCCK.WhiteHeatChronologicalRows
section Coordinates
variable {X : Type*} [MeasurableSpace X]

/-- Inverse splitting retains the original latest time-space coordinate. -/
theorem lastSplit_symm_last (n : ℕ) (z : ℝ × (X × (Fin n → ℝ × X))) :
    (WhiteTemporalRows.lastSplit (X := X) n).symm z (Fin.last n) = (z.1, z.2.1) := by
  have h := (WhiteTemporalRows.lastSplit (X := X) n).apply_symm_apply z
  rw [WhiteTemporalRows.lastSplit_apply] at h
  exact congrArg (fun a : ℝ × (X × (Fin n → ℝ × X)) ↦ (a.1, a.2.1)) h

/-- Inverse splitting retains every original earlier coordinate. -/
theorem lastSplit_symm_prefix (n : ℕ) (z : ℝ × (X × (Fin n → ℝ × X))) :
    (fun i ↦ (WhiteTemporalRows.lastSplit (X := X) n).symm z i.castSucc) = z.2.2 := by
  have h := (WhiteTemporalRows.lastSplit (X := X) n).apply_symm_apply z
  rw [WhiteTemporalRows.lastSplit_apply] at h
  exact congrArg (fun a : ℝ × (X × (Fin n → ℝ × X)) ↦ a.2.2) h

/-- The original chain has its literal latest-time heat-factor recursion under splitting. -/
theorem chain_lastSplit_symm (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ)
    (β : ℝ) (n : ℕ) (z : ℝ × (X × (Fin n → ℝ × X))) (t : ℝ) (x : X) :
    WhiteHeatChainRecursion.chain p initial β (n + 1)
      ((WhiteTemporalRows.lastSplit (X := X) n).symm z) t x =
      if 0 < z.1 ∧ z.1 < t then β * p (t - z.1) x z.2.1 *
        WhiteHeatChainRecursion.chain p initial β n z.2.2 z.1 z.2.1 else 0 := by
  rw [WhiteHeatChainRecursion.chain, lastSplit_symm_last, lastSplit_symm_prefix]
end Coordinates

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
local notation "O" => WhiteHeatKernelSource.orderedTensor μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb
local notation "S" => WhiteHeatKernelSource.kernelTensor μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb
local notation "v₀" => HeatInitialProfile.value μ p u₀
local notation "P" => WhiteHeatChainMeasure.tuple μ

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- The actual original ordered heat tensor as an original chronological kernel. -/
def orderedKernel (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    GivenChronologicalCreation.Kernel D basis (n + 1) :=
  (WhiteChronologicalRows.supportedEquivalence μ D basis (Nat.succ_pos n)).symm
    ⟨O n t ht x, WhiteSourceChaosEnergy.ordered_supported μ p hp hn hmass hsym hCK r C
      hu hr hC β u₀ h₀ hb n t ht x⟩

/-- Its full temporal tensor is precisely the original ordered heat tensor. -/
theorem orderedKernel_val (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    (orderedKernel μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x).val =
      O n t ht x := rfl

/-- The actual complete row reads as the original ordered source kernel. -/
abbrev read_orderedKernel_ae (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :=
  Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun w ↦
    congrArg (fun f : Lp ℝ 2 (P (n + 1)) ↦ f w)
    (WhitePhysicalTensorRows.read_row μ D basis n
      (orderedKernel μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x))))
    (WhiteHeatKernelSource.orderedTensor_ae μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb n t ht x)

/-- The same original row has the literal all-order source chain representative. -/
abbrev read_chain_ae (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :=
  Filter.EventuallyEq.trans (read_orderedKernel_ae μ p hp hn hmass hsym hCK
    r C hu hr hC β u₀ h₀ hb D basis
    n t ht x) (Filter.Eventually.of_forall (fun w ↦
      (WhiteHeatChainRecursion.chain_eq_ordered p v₀ β n w t x).symm))

/-- The actual chronological kernel retains the literal raw source chain. -/
theorem tensor_chain_ae (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    WhiteHeatTensor.equivalence μ (n + 1)
      (orderedKernel μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
        D basis n t ht x).val =ᵐ[P (n + 1)]
      (fun w ↦ WhiteHeatChainRecursion.chain p v₀ β (n + 1) w t x) := by
  rw [orderedKernel_val]
  exact Filter.EventuallyEq.trans
    (WhiteHeatKernelSource.orderedTensor_ae μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb n t ht x)
    (Filter.Eventually.of_forall (fun w ↦
      (WhiteHeatChainRecursion.chain_eq_ordered p v₀ β n w t x).symm))

/-- Original a.e. positive-time/space/prior sections retain the literal heat-chain recursion. -/
theorem physical_chain_sections (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure,
      (fun z : X × (Fin n → ℝ × X) ↦ if 0 < s ∧ s < t then β * p (t - s) x z.1 *
        WhiteHeatChainRecursion.chain p v₀ β n z.2 s z.1 else 0) =ᵐ[μ.prod (P n)]
      (WhiteChronologicalRows.value μ D basis n (GivenChronologicalRows.row D basis n
        (orderedKernel μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x)
          s.toNNReal) : X × (Fin n → ℝ × X) → ℝ) := by
  have hs := WhitePhysicalRowSections.sections_of_tensor_ae μ D basis n
    (orderedKernel μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x)
    (tensor_chain_ae μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x)
  filter_upwards [hs] with s hs
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun z ↦
    (chain_lastSplit_symm p v₀ β n (s, z) t x).symm)) hs

variable [Q.IsComplete]

/-- The constructed original predictable row has exactly the source chaos integral. -/
theorem integral_lift_kernel (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    GivenChronologicalCreation.integral D basis
      (GivenChronologicalCreation.lift D basis n
        (orderedKernel μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x)) =
      HilbertWienerTransport.integral D basis (n + 1) (S n t ht x) := by
  calc
    _ = MultipleWienerIntegral.integral D basis (n + 1)
        (orderedKernel μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
          D basis n t ht x).val :=
      GivenChronologicalCreation.integral_lift_multiple D basis n _
    _ = MultipleWienerIntegral.integral D basis (n + 1) (O n t ht x) :=
      congrArg (MultipleWienerIntegral.integral D basis (n + 1))
        (orderedKernel_val μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x)
    _ = MultipleWienerIntegral.integral D basis (n + 1)
        (PAM.OrderedWienerTensor.average (WhiteNoiseSpace.Space μ) (n + 1) (O n t ht x)) :=
      (MultipleWienerIntegral.integral_average D basis (n + 1) _).symm
    _ = MultipleWienerIntegral.integral D basis (n + 1) (S n t ht x).val :=
      congrArg (MultipleWienerIntegral.integral D basis (n + 1))
        (WhiteTensorAveraging.Source.kernel_eq_average_ordered μ p hp hn hmass hsym hCK
          r C hu hr hC β u₀ h₀ hb n t ht x).symm
    _ = _ := MultipleWienerIntegral.integral_symmetric D basis (n + 1) _
end BCCK.WhiteHeatChronologicalRows
