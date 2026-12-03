module
public import BCCK.WhiteSourceChaosEnergy
public import BCCK.SourceWienerCentering

/-! # Actual original white heat-chaos series, including the literal mean kernel

Genuine factorial source energies and positive damping give absolute L²
summability on the SAME original given noise/law. This constructs a random
L² class; identifying the complete mild SPDE remains a separate obligation.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.WhiteSourceChaosSum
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
local notation "T" => WhiteNoiseSpace.Space μ
local notation "v₀" => HeatInitialProfile.value μ p u₀

/-- ALL actual original source kernels, including the literal deterministic heat mean at degree zero. -/
def kernels (t : ℝ) (ht : 0 < t) (x : X) : (k : ℕ) → HilbertWienerTransport.Kernel (Lp ℝ 2 μ) k
  | 0 => PAM.OrderedWienerFull.scalarKernel T (v₀ t x)
  | n + 1 => WhiteHeatKernelSource.kernelTensor μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb n t ht x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "K" => kernels μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "I" => HilbertWienerTransport.integral D basis

/-- Actual original chaos-integral energies have the uniform all-order original geometric bound. -/
theorem norm_integral_sq_le (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 < t) (x : X) (k : ℕ) :
    ‖I k (K t ht x k)‖ ^ 2 ≤
      (lpNorm u₀ ∞ μ) ^ 2 * (β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ) ^ k *
        Real.exp (ρ * t) := by
  cases k with
  | zero =>
    rw [kernels, HilbertWienerTransport.integral_zero,
      (PAM.OrderedWienerFull.constant D.indexedNoise).norm_map, Real.norm_eq_abs, sq_abs,
      pow_zero, mul_one]
    exact (HeatInitialProfile.square_value_le μ p hn hmass u₀ hb t ht x).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (mul_nonneg hρ.le ht.le)))
  | succ n =>
    rw [HilbertWienerTransport.norm_integral_sq]
    exact WhiteSourceChaosEnergy.energy_le μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb ρ hρ n t ht x

/-- A contracting genuine one-step coefficient gives absolute original L² summability. -/
theorem summable_integral_of_ratio (ρ : ℝ) (hρ : 0 < ρ)
    (hκ : β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ < 1)
    (t : ℝ) (ht : 0 < t) (x : X) : Summable (fun k ↦ I k (K t ht x k)) := by
  let κ := β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ
  have hκ₀ : 0 ≤ κ :=
    mul_nonneg (sq_nonneg β) (WhiteHeatChainEnergy.lagConstant_nonneg r C ρ hr hC hρ)
  have hq : Real.sqrt κ < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    simpa only [one_pow] using hκ
  have hs := (summable_geometric_of_lt_one (Real.sqrt_nonneg κ) hq).mul_left
    (Real.sqrt ((lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t)))
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).mp
  calc
    _ ≤ (lpNorm u₀ ∞ μ) ^ 2 * κ ^ k * Real.exp (ρ * t) :=
      norm_integral_sq_le μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis ρ hρ t ht x k
    _ = (Real.sqrt ((lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t)) * Real.sqrt κ ^ k) ^ 2 := by
      conv_rhs =>
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
          ← pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hκ₀]
      ring

/-- EVERY original coupling has an actual absolutely convergent original white heat-chaos series. -/
theorem summable_integral (t : ℝ) (ht : 0 < t) (x : X) :
    Summable (fun k ↦ I k (K t ht x k)) := by
  obtain ⟨ρ, hρ, hκ⟩ := WhiteHeatDamping.exists_damping r C β 1 hr zero_lt_one
  exact summable_integral_of_ratio μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
    D basis ρ (lt_of_lt_of_le zero_lt_one hρ) hκ t ht x

/-- The actual original white heat-chaos L² random variable, with its literal degree-zero mean. -/
def value (t : ℝ) (ht : 0 < t) (x : X) : Lp ℝ 2 P := ∑' k, I k (K t ht x k)

/-- The full literal original white heat-kernel expansion converges to its actual L² sum. -/
theorem hasSum_value (t : ℝ) (ht : 0 < t) (x : X) :
    HasSum (fun k ↦ I k (K t ht x k))
      (value μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x) :=
  (summable_integral μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x).hasSum

/-- Original expectation is EXACTLY the original initial heat profile, not an extra mean premise. -/
theorem expectation_value (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, value μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x ω ∂P) =
      v₀ t x := by
  have h := SourceWienerCentering.coefficient_eq_expectation D basis (K t ht x) _
    (hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x)
  rw [← h]
  exact PAM.OrderedWienerFull.scalar_coe T (v₀ t x)

/-- The actual original chaos sum has the original all-order geometric second-moment bound. -/
theorem norm_value_sq_le (ρ : ℝ) (hρ : 0 < ρ)
    (hκ : β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ < 1)
    (t : ℝ) (ht : 0 < t) (x : X) :
    ‖value μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x‖ ^ 2 ≤
      (lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t) *
        ∑' k : ℕ, (β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ) ^ k := by
  let κ := β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ
  have hκ₀ : 0 ≤ κ :=
    mul_nonneg (sq_nonneg β) (WhiteHeatChainEnergy.lagConstant_nonneg r C ρ hr hC hρ)
  have hm := (summable_geometric_of_lt_one hκ₀ hκ).mul_left
    ((lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t))
  have he := HilbertWienerTransport.hasSum_energy D basis (K t ht x) _
    (hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x)
  rw [← he.tsum_eq]
  calc
    _ ≤ ∑' k : ℕ, ((lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t)) * κ ^ k := by
      apply he.summable.tsum_le_tsum (fun k ↦ ?_) hm
      have h := norm_integral_sq_le μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis ρ hρ t ht x k
      rw [HilbertWienerTransport.norm_integral_sq] at h
      exact h.trans_eq (by ring)
    _ = _ := tsum_mul_left

end BCCK.WhiteSourceChaosSum
