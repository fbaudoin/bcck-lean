module
public import BCCK.WhiteHeatChronologicalRows
public import BCCK.PredictableIntegralSupport
/-! # Genuine temporal support of actual original white heat-chain rows

Actual original physical section representatives and injectivity of their
proved scalar isometry force the deterministic row to vanish outside (0,t).
Genuine measure-preserving time transport gives the SAME support in original
nonnegative time. No row-support or adaptation conclusion is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteHeatRowSupport
/-- Actual scalar section zeros determine original vector zeros by the genuine isometry. -/
theorem zero_of_sections {A V Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : Measure A) (η : Measure Z) (J : V →ₗᵢ[ℝ] Lp ℝ 2 η)
    (v : A → V) (S : A → Prop) (F : A → Z → ℝ) [∀ a, Decidable (S a)]
    (h : ∀ᵐ a ∂ν, (fun z ↦ if S a then F a z else 0) =ᵐ[η] (J (v a) : Z → ℝ)) :
    ∀ᵐ a ∂ν, ¬S a → v a = 0 := by
  filter_upwards [h] with a ha hnot
  apply J.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [ha, Lp.coeFn_zero ℝ 2 η] with z hz hzero
  rw [ite_eq_right hnot] at hz
  exact hz.symm.trans hzero.symm

/-- Genuine original measure transport preserves the proved temporal support. -/
theorem nn_support_of_real {V : Type*} [Zero V] (v : ℝ≥0 → V) (t : ℝ)
    (h : ∀ᵐ s ∂TemporalNoise.timeMeasure, ¬(0 < s ∧ s < t) → v s.toNNReal = 0) :
    ∀ᵐ s : ℝ≥0 ∂PAM.HilbertStepEnergy.timeMeasure, ¬(0 < s ∧ (s : ℝ) < t) → v s = 0 := by
  have hs := PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae h
  filter_upwards [hs] with s hs hnot
  have hn : ¬(0 < (s : ℝ) ∧ (s : ℝ) < t) := by
    intro he
    apply hnot
    exact ⟨by exact_mod_cast he.1, he.2⟩
  simpa only [Real.toNNReal_coe] using hs hn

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


variable [Q.IsComplete]
local notation "OK" => WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis

/-- The actual original deterministic heat row vanishes outside its original real-time interval. -/
abbrev row_zero_outside (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :=
  zero_of_sections TemporalNoise.timeMeasure (μ.prod (P n))
    (WhiteChronologicalRows.value μ D basis n)
    (fun s : ℝ ↦ GivenChronologicalRows.row D basis n (OK n t ht x) s.toNNReal)
    (fun s ↦ 0 < s ∧ s < t)
    (fun s z ↦ β * p (t - s) x z.1 * WhiteHeatChainRecursion.chain p v₀ β n z.2 s z.1)
    (WhiteHeatChronologicalRows.physical_chain_sections μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb D basis n t ht x)

/-- The SAME actual original row has its proved support in original nonnegative time. -/
abbrev row_zero_outside_nn (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :=
  nn_support_of_real
    (fun s : ℝ≥0 ↦ GivenChronologicalRows.row D basis n (OK n t ht x) s) t
    (row_zero_outside μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x)

end BCCK.WhiteHeatRowSupport
