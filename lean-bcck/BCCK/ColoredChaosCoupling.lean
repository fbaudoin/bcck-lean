module

public import BCCK.ColoredSourceChaosSum
public import BCCK.WhiteChaosCoupling
public import BCCK.GivenSpectralCoupling

/-! # Exact coupling homogeneity of the original colored heat-chaos sum -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace BCCK.ColoredChaosCoupling

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  (t : ℝ) (ht : 0 < t) (x : X)
local notation "v₀" => HeatInitialProfile.value μ p u₀
local notation "Hγ" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "K" => fun b ↦ ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb b t ht x
local notation "hRK" => RieszKernel.measurable γ p k.measurable
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p k.measurable k.nonneg k.mass
  r C hu k.symmetric k.chapman γ hγ hγr
local notation "V" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "G" => fun b ↦ ColoredHeatKernelSymmetry.kernelTest μ p k.measurable k.nonneg
  k.mass k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb b

set_option maxHeartbeats 850000 in
theorem kernels_mul (b a : ℝ) (n : ℕ) : K (b*a) n = a ^ n • K b n := by
  cases n with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ n =>
    let m := n+1
    have he : G (b*a) n t ht x = a ^ m • G b n t ht x := by
      apply Subtype.ext
      funext q
      change ColoredHeatKernel.rawKernel μ p u₀ (b*a) n t x q =
        a ^ m * ColoredHeatKernel.rawKernel μ p u₀ b n t x q
      exact WhiteChaosCoupling.raw_kernel_mul p v₀ b a n (fun i ↦ (q.1 i,q.2 i)) t x
    apply Subtype.ext
    change V m (G (b*a) n t ht x) = a ^ m • V m (G b n t ht x)
    exact (congrArg (V m) he).trans
      (CovarianceTemporalTests.vector_smul μ hRK (spanningSets μ) (measurableSet_spanningSets μ)
        Cut (RieszProductCutoffs.eventually_mem_cutoff μ) m (a ^ m) (G b n t ht x))

variable {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))
local notation "Noise" => HilbertNoisePresentation.unitMass (H := Hγ)
local notation "N" => D.indexedNoise
local notation "U" => fun b ↦ ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb b D basis t ht x

set_option maxHeartbeats 700000 in
theorem damping_amplified (b : ℝ) (s : ℝ≥0) :
    PAM.WienerDamping.damping Noise N s (U (b * Real.exp (s : ℝ))) = U b := by
  apply GivenSpectralCoupling.damping_sum D basis s (K b) (K (b * Real.exp (s : ℝ)))
  · exact ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb b
      D basis t ht x
  · exact ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb
      (b * Real.exp (s : ℝ)) D basis t ht x
  · exact kernels_mul μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb t ht x b (Real.exp (s : ℝ))

end BCCK.ColoredChaosCoupling
