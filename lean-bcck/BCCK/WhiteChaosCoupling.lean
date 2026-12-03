module

public import BCCK.WhiteSourceChaosSum
public import PAM.WienerDamping

/-! # Exact coupling homogeneity of the original white heat-chaos sum -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace BCCK.WhiteChaosCoupling

variable {X : Type*} (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ)

omit p initial in
theorem pow_exp_mul (s : ℝ) (n : ℕ) :
    Real.exp (-(n : ℝ) * s) * Real.exp s ^ n = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  convert Real.exp_zero using 2
  ring

theorem raw_kernel_mul (b a : ℝ) (n : ℕ) (w : Fin (n+1) → ℝ × X) (t : ℝ) (x : X) :
    WhiteHeatKernelMembership.kernel p initial (b*a) n t x w =
      a ^ (n+1) * WhiteHeatKernelMembership.kernel p initial b n t x w := by
  rw [WhiteHeatKernelMembership.kernel, WhiteHeatKernelMembership.kernel,
    HeatChaosKernel.kernel_sorted, HeatChaosKernel.kernel_sorted]
  unfold HeatChaosKernel.ordered
  split_ifs
  · simp only [HeatChaosKernel.product, mul_pow]
    ring
  · simp only [mul_zero]

variable {Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  (t : ℝ) (ht : 0 < t) (x : X)
local notation "v₀" => HeatInitialProfile.value μ p u₀
local notation "K" => fun b ↦ WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu hr hC b u₀ h₀ hb t ht x

theorem kernels_mul (b a : ℝ) (n : ℕ) : K (b*a) n = a ^ n • K b n := by
  cases n with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ n =>
    apply Subtype.ext
    apply (WhiteHeatTensor.equivalence μ (n+1)).injective
    change WhiteHeatTensor.equivalence μ (n+1) (K (b*a) (n+1)).val =
      WhiteHeatTensor.equivalence μ (n+1) (a ^ (n+1) • (K b (n+1)).val)
    rw [map_smul]
    apply Lp.ext
    filter_upwards [
      WhiteHeatKernelSource.kernelTensor_ae μ p k.measurable k.nonneg k.mass k.symmetric
        k.chapman r C hu hr hC (b*a) u₀ h₀ hb n t ht x,
      WhiteHeatKernelSource.kernelTensor_ae μ p k.measurable k.nonneg k.mass k.symmetric
        k.chapman r C hu hr hC b u₀ h₀ hb n t ht x,
      Lp.coeFn_smul (a ^ (n+1)) (WhiteHeatTensor.equivalence μ (n+1) (K b (n+1)).val)]
      with w h1 h2 h3
    exact h1.trans ((raw_kernel_mul p v₀ b a n w t x).trans
      ((congrArg (a ^ (n+1) * ·) h2.symm).trans h3.symm))

variable {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "G" => HilbertNoisePresentation.unitMass (H := Lp ℝ 2 μ)
local notation "N" => D.indexedNoise
local notation "I" => HilbertWienerTransport.integral D basis
local notation "U" => fun b ↦ WhiteSourceChaosSum.value μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu hr hC b u₀ h₀ hb D basis t ht x

set_option maxHeartbeats 700000 in
theorem damping_amplified (b : ℝ) (s : ℝ≥0) :
    PAM.WienerDamping.damping G N s (U (b * Real.exp (s : ℝ))) = U b := by
  have ha := (PAM.WienerDamping.damping G N s).hasSum
    (WhiteSourceChaosSum.hasSum_value μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
      r C hu hr hC (b * Real.exp (s : ℝ)) u₀ h₀ hb D basis t ht x)
  have hb' := WhiteSourceChaosSum.hasSum_value μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu hr hC b u₀ h₀ hb D basis t ht x
  have he (n : ℕ) :
      PAM.WienerDamping.damping G N s (I n (K (b * Real.exp (s : ℝ)) n)) =
        I n (K b n) := by
    change PAM.WienerDamping.damping G N s
      (PAM.OrderedWienerFull.integral G N n
        (HilbertWienerTransport.kernelEquivalence D basis n (K (b * Real.exp (s : ℝ)) n))) = _
    calc
      _ = Real.exp (-((n : ℝ) * s)) • I n (K (b * Real.exp (s : ℝ)) n) :=
        PAM.WienerDamping.damping_integral G N s n
          (HilbertWienerTransport.kernelEquivalence D basis n (K (b * Real.exp (s : ℝ)) n))
      _ = Real.exp (-((n : ℝ) * s)) • I n (Real.exp (s : ℝ) ^ n • K b n) :=
        congrArg (fun f ↦ Real.exp (-((n : ℝ) * s)) • I n f)
          (kernels_mul p μ k r C hu hr hC u₀ h₀ hb t ht x b (Real.exp (s : ℝ)) n)
      _ = _ := by
        rw [map_smul, smul_smul]
        have hc : Real.exp (-((n : ℝ) * s)) * Real.exp (s : ℝ) ^ n = 1 := by
          rw [show -((n : ℝ) * s) = -(n : ℝ) * s by ring, pow_exp_mul]
        rw [hc, one_smul]
  exact (show HasSum (fun n ↦ I n (K b n))
      (PAM.WienerDamping.damping G N s (U (b * Real.exp (s : ℝ)))) by
    simpa only [Function.comp_apply, he] using ha).unique hb'

end BCCK.WhiteChaosCoupling
