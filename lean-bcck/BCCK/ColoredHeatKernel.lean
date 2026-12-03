module

public import BCCK.FiniteJointCovariance
public import BCCK.ColoredHeatTensorProperties
public import BCCK.MultipleWienerIntegral

/-! # Actual factorial-normalized colored source heat kernels

The literal physical source kernel, including beta^k/k!, is a full joint
covariance test and defines an original H_alpha tensor. Strict chronological
support derives its exact absolute-energy factorial. Actual tensor and
given-noise multiple-integral bounds follow on the original probability space.
Completed tensor symmetry and the colored physical Ito recursion remain separate.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.ColoredHeatChainSupport
variable {X : Type*} (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)
local notation "Raw" => ColoredHeatChainMeasure.separatedChain p initial β

theorem zero_unless_chronological (n : ℕ) (T : ℝ) (x : X) (a : Fin n → ℝ)
    (ha : ¬HeatChaosKernel.chronological a T) : (fun y ↦ Raw n T x (a, y)) = 0 := by
  classical
  cases n with
  | zero =>
    exfalso
    apply ha
    simp [HeatChaosKernel.chronological, StrictMono]
  | succ n =>
    funext y
    change WhiteHeatChainRecursion.chain p initial β (n + 1) (fun i ↦ (a i, y i)) T x = 0
    rw [WhiteHeatChainRecursion.chain_eq_ordered]
    exact ite_eq_right ha

theorem slot_unique (n : ℕ) (T : ℝ) (x : X) (a : Fin n → ℝ)
    (q r : Equiv.Perm (Fin n))
    (hq : (fun y ↦ FiniteJointCovariance.slotPermute q (Raw n T x) (a, y)) ≠ 0)
    (hr : (fun y ↦ FiniteJointCovariance.slotPermute r (Raw n T x) (a, y)) ≠ 0) :
    q = r := by
  have hchrono (s : Equiv.Perm (Fin n))
      (hs : (fun y ↦ FiniteJointCovariance.slotPermute s (Raw n T x) (a, y)) ≠ 0) :
      HeatChaosKernel.chronological (a ∘ s) T := by
    by_contra hnot
    apply hs
    funext y
    exact congrFun (zero_unless_chronological p initial β n T x (a ∘ s) hnot) (y ∘ s)
  exact (HeatChaosKernel.permutation_eq_sort a q (hchrono q hq).1).trans
    (HeatChaosKernel.permutation_eq_sort a r (hchrono r hr).1).symm

theorem scalarAverage_source (n : ℕ) (T : ℝ) (x : X) :
    FiniteJointCovariance.scalarAverage (n + 1) (Raw (n + 1) T x) =
      (fun q ↦ HeatChaosKernel.kernel p initial β n q.1 q.2 T x) := by
  classical
  funext q
  simp only [FiniteJointCovariance.scalarAverage, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, FiniteJointCovariance.slotPermute]
  rw [HeatChaosKernel.kernel]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact WhiteHeatChainRecursion.chain_eq_ordered p initial β n
    (fun i ↦ ((q.1 ∘ s) i, (q.2 ∘ s) i)) T x

end BCCK.ColoredHeatChainSupport

namespace BCCK.ColoredHeatKernel
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (hu₀ : Measurable u₀) (huBound : MemLp u₀ ∞ μ) (β : ℝ)
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "Raw" => ColoredHeatTensor.raw μ p u₀ β

def rawKernel (n : ℕ) (T : ℝ) (x : X) (q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → X)) : ℝ :=
  HeatChaosKernel.kernel p (HeatInitialProfile.value μ p u₀) β n q.1 q.2 T x


omit [SigmaFinite μ] in
private theorem average_raw (n : ℕ) (T : ℝ) (x : X) :
    FiniteJointCovariance.scalarAverage (n + 1) (Raw (n + 1) T x) =
      rawKernel μ p u₀ β n T x :=
  ColoredHeatChainSupport.scalarAverage_source p (HeatInitialProfile.value μ p u₀) β n T x

include hp hn hmass hsym hCK hu hγ h2γr hC hD hu₀ huBound in
private theorem ordered_mem (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    Raw n T x ∈ JointCovarianceTests.space (TM n) (PX n)
      (FiniteFactorKernel.measurable_kernel hRK n) :=
  ⟨ColoredHeatTensor.measurable_raw μ p hp u₀ hu₀ β n T x,
    ColoredHeatTensor.energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x⟩

include hp hn hmass hsym hCK hu hγ h2γr hC hD hu₀ huBound in
theorem kernel_mem (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    rawKernel μ p u₀ β n T x ∈ JointCovarianceTests.space (TM (n + 1)) (PX (n + 1))
      (FiniteFactorKernel.measurable_kernel hRK (n + 1)) := by
  rw [← average_raw μ p u₀ β n T x]
  exact FiniteJointCovariance.scalarAverage_mem μ hRK (n + 1)
    (ordered_mem μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD u₀ hu₀ huBound β
      (n + 1) T hT x)

include hp hn hmass hsym hCK hu hγ h2γr hC hD hu₀ huBound in
theorem kernel_energy (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    AdmissibleJointFields.energy (TM (n + 1)) (PX (n + 1)) (K := FK (n + 1))
      (rawKernel μ p u₀ β n T x) =
      ENNReal.ofReal (((n + 1).factorial : ℝ)⁻¹) *
        ColoredHeatChainMeasure.energy μ p (HeatInitialProfile.value μ p u₀) β
          (K := RK) (n + 1) T x := by
  have he := FiniteJointCovariance.scalarAverage_energy μ hRK (n + 1)
    (ordered_mem μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD u₀ hu₀ huBound β
      (n + 1) T hT x)
    (ColoredHeatChainSupport.slot_unique p (HeatInitialProfile.value μ p u₀) β (n + 1) T x)
  rw [average_raw μ p u₀ β n T x] at he
  exact he

include hp hn hmass hsym hCK hu hγ h2γr hC hD hu₀ huBound in
theorem kernel_energy_bound (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    AdmissibleJointFields.energy (TM (n + 1)) (PX (n + 1)) (K := FK (n + 1))
      (rawKernel μ p u₀ β n T x) ≤
      ENNReal.ofReal (((n + 1).factorial : ℝ)⁻¹) *
        ENNReal.ofReal (lpNorm u₀ ∞ μ ^ 2 *
          ColoredHeatChainEnergy.lagConstant γ r C ρ β ^ (n + 1) * Real.exp (ρ * T)) := by
  rw [kernel_energy μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
    u₀ hu₀ huBound β n T hT x]
  exact mul_le_mul' le_rfl
    (ColoredHeatChainEnergy.source_energy_bound μ p hp hn hmass hsym hCK r C hu
      γ hγ h2γr hC β u₀ hu₀ huBound ρ hρ hD (n + 1) T hT x)

def tensor (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    HilbertPower (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)) (n + 1) :=
  CovarianceTemporalTensor.ofEnergy μ hRK (spanningSets μ) (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) (n + 1) (rawKernel μ p u₀ β n T x)
    (kernel_mem μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x).1
    (kernel_mem μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x).2

end BCCK.ColoredHeatKernel

namespace BCCK.ColoredHeatKernel
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (hu₀ : Measurable u₀) (huBound : MemLp u₀ ∞ μ) (β : ℝ)
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "Raw" => ColoredHeatTensor.raw μ p u₀ β


local notation "Ker" => rawKernel μ p u₀ β
local notation "Tensor" => tensor μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
  u₀ hu₀ huBound β
local notation "Mem" => kernel_mem μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
  u₀ hu₀ huBound β
local notation "Read" => ColoredHeatTensorProperties.read μ p hp hn hmass hsym hCK r C hu
  γ hγ h2γr
local notation "Cut" =>
  RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr

theorem read_tensor (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    Read (n + 1) (Tensor n T hT x) =
      AdmissibleJointFields.fieldOfEnergy (TM (n + 1)) (PX (n + 1))
        (FiniteFactorKernel.measurable_kernel hRK (n + 1)) (Ker n T x)
        (Mem n T hT x).1 (Mem n T hT x).2 :=
  CovarianceTemporalTensor.equivalence_ofEnergy μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) (n + 1)
    (Ker n T x) (Mem n T hT x).1 (Mem n T hT x).2

theorem norm_tensor_sq_le_energy (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ENNReal.ofReal (‖Tensor n T hT x‖ ^ 2) ≤
      AdmissibleJointFields.energy (TM (n + 1)) (PX (n + 1)) (K := FK (n + 1)) (Ker n T x) := by
  have hn := (Read (n + 1)).norm_map (Tensor n T hT x)
  rw [read_tensor] at hn
  rw [← hn]
  exact CovarianceFieldEnergy.norm_field_sq_le (TM (n + 1)) (PX (n + 1))
    (FiniteFactorKernel.measurable_kernel hRK (n + 1)) (Mem n T hT x).1 (Mem n T hT x).2

theorem factorial_norm_tensor_sq_bound (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ((n + 1).factorial : ℝ) * ‖Tensor n T hT x‖ ^ 2 ≤
      lpNorm u₀ ∞ μ ^ 2 * ColoredHeatChainEnergy.lagConstant γ r C ρ β ^ (n + 1) *
        Real.exp (ρ * T) := by
  have hb := (norm_tensor_sq_le_energy μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
    u₀ hu₀ huBound β n T hT x).trans
      (kernel_energy_bound μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
        u₀ hu₀ huBound β ρ hρ n T hT x)
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hc : ENNReal.ofReal ((n + 1).factorial : ℝ) *
      ENNReal.ofReal (((n + 1).factorial : ℝ)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hf.le, mul_inv_cancel₀ hf.ne', ENNReal.ofReal_one]
  have he := mul_le_mul' (le_rfl : ENNReal.ofReal ((n + 1).factorial : ℝ) ≤ _) hb
  rw [← mul_assoc, hc, one_mul, ← ENNReal.ofReal_mul hf.le] at he
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp he
  exact mul_nonneg (mul_nonneg (sq_nonneg _)
    (pow_nonneg (ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ h2γr hC β ρ hρ hD)
      (n + 1))) (Real.exp_pos _).le

end BCCK.ColoredHeatKernel

namespace BCCK.ColoredHeatKernel
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (hu₀ : Measurable u₀) (huBound : MemLp u₀ ∞ μ) (β : ℝ)
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "Raw" => ColoredHeatTensor.raw μ p u₀ β


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p hp) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
local notation "Tensor" => tensor μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
  u₀ hu₀ huBound β

def coefficient (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) : Lp ℝ 2 P :=
  MultipleWienerIntegral.integral D basis (n + 1) (Tensor n T hT x)

abbrev norm_coefficient_sq_bound (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  (MultipleWienerIntegral.norm_integral_sq_le D basis (n + 1) (Tensor n T hT x)).trans
    (factorial_norm_tensor_sq_bound μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β ρ hρ n T hT x)

end BCCK.ColoredHeatKernel
