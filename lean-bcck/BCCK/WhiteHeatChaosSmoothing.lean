module

public import BCCK.WhiteHeatSmoothing
public import BCCK.WhiteSourceChaosSum
public import BCCK.WienerSmoothingLimit

/-! # The actual smoothed white heat-chaos sum converges to its original value -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.WhiteHeatChaosSmoothing

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C)
  (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (T : ℝ) (hT : 0 < T) (x : X)
local notation "d" => fun t ht x ↦ hu t ht x x
local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb T hT x
local notation "S" => WhiteHeatSmoothing.symmetric μ p s
local notation "U" => WhiteSourceChaosSum.value μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb D basis T hT x

def value : ℝ≥0 → Lp ℝ 2 P := WienerSmoothingLimit.value D basis S K

theorem summable_norm_source :
    Summable (fun n ↦ ‖HilbertWienerTransport.integral D basis n (K n)‖) := by
  obtain ⟨ρ, hρ, hratio⟩ := WhiteHeatDamping.exists_damping r C β 1 hr zero_lt_one
  have hρ' := zero_lt_one.trans_le hρ
  let δ := β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ
  let M := lpNorm u₀ ∞ μ ^ 2 * Real.exp (ρ * T)
  have hδ : 0 ≤ δ := mul_nonneg (sq_nonneg β)
    (WhiteHeatChainEnergy.lagConstant_nonneg r C ρ hr hC hρ')
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hq : Real.sqrt δ < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    simpa only [one_pow] using hratio
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _
    ((summable_geometric_of_lt_one (Real.sqrt_nonneg δ) hq).mul_left (Real.sqrt M))
  intro n
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ (lpNorm u₀ ∞ μ) ^ 2 * δ ^ n * Real.exp (ρ * T) :=
      WhiteSourceChaosSum.norm_integral_sq_le μ p k.measurable k.nonneg k.mass k.symmetric
        k.chapman r C d hr hC β u₀ h₀ hb D basis ρ hρ' T hT x n
    _ = (Real.sqrt M * Real.sqrt δ ^ n) ^ 2 := by
      conv_rhs =>
        rw [mul_pow, Real.sq_sqrt hM, ← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt hδ]
      dsimp only [M]
      ring

theorem continuous_value :
    Continuous (value μ p k s r C hu hr hC β u₀ h₀ hb D basis T hT x) :=
  WienerSmoothingLimit.continuous_value D basis S K
    (WhiteHeatSmoothing.norm_symmetric_le μ p k s r C hu)
    (WhiteHeatSmoothing.continuous_symmetric μ p k s r C hu)
    (summable_norm_source μ p k r C hu hr hC β u₀ h₀ hb D basis T hT x)

theorem value_zero : value μ p k s r C hu hr hC β u₀ h₀ hb D basis T hT x 0 = U := by
  have hfix (n : ℕ) : S 0 n (K n) = K n :=
    congrArg (fun L ↦ L (K n)) (WhiteHeatSmoothing.symmetric_zero μ p s n)
  exact WienerSmoothingLimit.value_eq D basis S K 0 hfix

theorem tendsto_zero :
    Tendsto (value μ p k s r C hu hr hC β u₀ h₀ hb D basis T hT x)
      (𝓝 0) (𝓝 U) := by
  rw [← value_zero μ p k s r C hu hr hC β u₀ h₀ hb D basis T hT x]
  exact (continuous_value μ p k s r C hu hr hC β u₀ h₀ hb D basis T hT x).tendsto 0

end BCCK.WhiteHeatChaosSmoothing
