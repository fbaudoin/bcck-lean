module
public import BCCK.ColoredHeatDamping
public import BCCK.ColoredHeatKernelSymmetry
public import BCCK.SourceWienerCentering
public import BCCK.SourceHeatKernelProperties

/-! # Actual original colored heat-chaos series, including the literal mean kernel

Genuine factorial source energies and positive damping give absolute L²
summability on the SAME original given noise/law. This constructs a random
L² class; identifying the complete mild SPDE remains a separate obligation.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 900000
namespace BCCK.ColoredSourceChaosSum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => TemporalNoise.Space H
local notation "v₀" => HeatInitialProfile.value μ p u₀

/-- ALL actual original source kernels, including the literal deterministic heat mean at degree zero. -/
def kernels (t : ℝ) (ht : 0 < t) (x : X) : (k : ℕ) → HilbertWienerTransport.Kernel H k
  | 0 => PAM.OrderedWienerFull.scalarKernel T (v₀ t x)
  | n + 1 => ColoredHeatKernelSymmetry.symmetricKernel μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β n t ht x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "K" => kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "I" => HilbertWienerTransport.integral D basis

/-- Actual original chaos-integral energies have the uniform all-order original geometric bound. -/
theorem norm_integral_sq_le (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 < t) (x : X) (m : ℕ) :
    ‖I m (K t ht x m)‖ ^ 2 ≤
      (lpNorm u₀ ∞ μ) ^ 2 * (ColoredHeatChainEnergy.lagConstant γ r C ρ β) ^ m *
        Real.exp (ρ * t) := by
  cases m with
  | zero =>
    rw [kernels, HilbertWienerTransport.integral_zero,
      (PAM.OrderedWienerFull.constant D.indexedNoise).norm_map, Real.norm_eq_abs, sq_abs,
      pow_zero, mul_one]
    exact (HeatInitialProfile.square_value_le μ p k.nonneg k.mass u₀ hb t ht x).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (mul_nonneg hρ.le ht.le)))
  | succ n =>
    rw [HilbertWienerTransport.norm_integral_sq]
    exact ColoredHeatKernel.factorial_norm_tensor_sq_bound μ p k.measurable k.nonneg k.mass
      k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β ρ hρ n t ht x

/-- A contracting genuine one-step coefficient gives absolute original L² summability. -/
theorem summable_norm_of_ratio (ρ : ℝ) (hρ : 0 < ρ)
    (hκ : ColoredHeatChainEnergy.lagConstant γ r C ρ β < 1)
    (t : ℝ) (ht : 0 < t) (x : X) : Summable (fun k ↦ ‖I k (K t ht x k)‖) := by
  let κ := ColoredHeatChainEnergy.lagConstant γ r C ρ β
  have hκ₀ : 0 ≤ κ :=
    ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ hγr hC β ρ hρ hD
  have hq : Real.sqrt κ < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    simpa only [one_pow] using hκ
  have hs := (summable_geometric_of_lt_one (Real.sqrt_nonneg κ) hq).mul_left
    (Real.sqrt ((lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t)))
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).mp
  calc
    _ ≤ (lpNorm u₀ ∞ μ) ^ 2 * κ ^ m * Real.exp (ρ * t) :=
      norm_integral_sq_le μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ρ hρ t ht x m
    _ = (Real.sqrt ((lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t)) * Real.sqrt κ ^ m) ^ 2 := by
      conv_rhs =>
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
          ← pow_mul, Nat.mul_comm m 2, pow_mul, Real.sq_sqrt hκ₀]
      ring

/-- EVERY original coupling has an actual absolutely convergent original colored heat-chaos series. -/
theorem summable_norm (t : ℝ) (ht : 0 < t) (x : X) :
    Summable (fun k ↦ ‖I k (K t ht x k)‖) := by
  obtain ⟨ρ, hρ, hκ⟩ := ColoredHeatDamping.exists_damping γ r C β 1 hD zero_lt_one
  exact summable_norm_of_ratio μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
    D basis ρ (lt_of_lt_of_le zero_lt_one hρ) hκ t ht x

/-- The actual original colored heat-chaos L² random variable, with its literal degree-zero mean. -/
def value (t : ℝ) (ht : 0 < t) (x : X) : Lp ℝ 2 P := ∑' k, I k (K t ht x k)

/-- The full literal original colored heat-kernel expansion converges to its actual L² sum. -/
theorem hasSum_value (t : ℝ) (ht : 0 < t) (x : X) :
    HasSum (fun k ↦ I k (K t ht x k))
      (value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x) :=
  (summable_norm μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x).of_norm.hasSum

/-- Original expectation is EXACTLY the original initial heat profile, not an extra mean premise. -/
theorem expectation_value (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x ω ∂P) =
      v₀ t x := by
  have h := SourceWienerCentering.coefficient_eq_expectation D basis (K t ht x) _
    (hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)
  rw [← h]
  exact PAM.OrderedWienerFull.scalar_coe T (v₀ t x)

/-- The actual original chaos sum has the original all-order geometric second-moment bound. -/
theorem norm_value_sq_le (ρ : ℝ) (hρ : 0 < ρ)
    (hκ : ColoredHeatChainEnergy.lagConstant γ r C ρ β < 1)
    (t : ℝ) (ht : 0 < t) (x : X) :
    ‖value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x‖ ^ 2 ≤
      (lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t) *
        ∑' k : ℕ, (ColoredHeatChainEnergy.lagConstant γ r C ρ β) ^ k := by
  let κ := ColoredHeatChainEnergy.lagConstant γ r C ρ β
  have hκ₀ : 0 ≤ κ :=
    ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ hγr hC β ρ hρ hD
  have hm := (summable_geometric_of_lt_one hκ₀ hκ).mul_left
    ((lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t))
  have he := HilbertWienerTransport.hasSum_energy D basis (K t ht x) _
    (hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)
  rw [← he.tsum_eq]
  calc
    _ ≤ ∑' k : ℕ, ((lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t)) * κ ^ k := by
      apply he.summable.tsum_le_tsum (fun m ↦ ?_) hm
      have h := norm_integral_sq_le μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
        D basis ρ hρ t ht x m
      rw [HilbertWienerTransport.norm_integral_sq] at h
      exact h.trans_eq (by ring)
    _ = _ := tsum_mul_left

end BCCK.ColoredSourceChaosSum
