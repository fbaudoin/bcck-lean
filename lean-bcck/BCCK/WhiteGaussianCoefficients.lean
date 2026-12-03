module

public import BCCK.WhiteGaussianPairing
public import BCCK.GaussianPathPowerHeatLimit
public import BCCK.GivenWickCoefficientPairing
public import BCCK.GaussianOrderedOccupation

/-! # The original Gaussian test coefficient equals the exact Brownian occupation power -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.WhiteGaussianCoefficients

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) (hstart : ∀ᵐ ω ∂P x, B 0 ω = x)

variable (ψ : X → ℝ) (hψ : Measurable ψ) (hL : MemLp ψ 2 μ)
  (M : ℝ) (hM : 0 ≤ M) (hbψ : ∀ y, ‖ψ y‖ ≤ M)

local notation "d" => fun t ht x ↦ hu t ht x x
local notation "H" => ElementaryTemporalIntegral.interval 0 T (hL.toLp ψ)
local notation "Kern" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb (T : ℝ) hT x
local notation "w" => u₀ ∘ B T
local notation "Diag" => PAM.WienerDiagonalTensor.diagonal (WhiteNoiseSpace.Space μ)

include s hB hp hlaw hadapt hsmp h₀n hstart hψ hM hbψ in
/-- The source coefficient is the true occupation moment, with its original
bounded initial value, coupling power, and reciprocal factorial. -/
theorem pair_power (n : ℕ) :
    inner ℝ (Kern (n + 1)) (Diag (n + 1) H) =
      ∫ a, GaussianOccupationMajorant.term B u₀ ψ T β (n + 1) a ∂P x := by
  let S := WhiteHeatSmoothing.symmetric μ p s
  let L := innerSL ℝ (Diag (n + 1) H)
  have hTransport := (WhiteHeatSmoothing.continuous_symmetric μ p k s r C hu
    (n + 1) (Kern (n + 1))).continuousAt (x := 0)
  have hLeft : Tendsto (fun ε : ℝ≥0 ↦ L (S ε (n + 1) (Kern (n + 1))))
      (𝓝[>] 0) (𝓝 (L (Kern (n + 1)))) := by
    have h := (L.continuous.tendsto _).comp hTransport.tendsto
    simpa only [Function.comp_def, S, WhiteHeatSmoothing.symmetric_zero,
      ContinuousLinearMap.id_apply] using h.mono_left nhdsWithin_le_nhds
  have hBmem := WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x
    (hlaw T (NNReal.coe_pos.mp hT) x) u₀ h₀ hb
  have hRight := GaussianPathPowerHeatLimit.of_marginals μ p k (P x) B hB ψ hψ M hM hbψ
    w hBmem T β (n + 1)
    (WhiteOccupationSectionError.tendsto_average μ p k s (P x) B hB x
      (fun t ht ↦ hlaw t ht x) ψ hψ hL)
  have hEq : (fun ε : ℝ≥0 ↦ L (S ε (n + 1) (Kern (n + 1)))) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∫ a, w a *
        (β * ∫ t in Ioo (0 : ℝ) T, HeatInitialProfile.value μ p ψ ε (B t.toNNReal a)) ^ (n + 1) /
          (n + 1).factorial ∂P x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let : IsSeparable (TemporalNoise.timeMeasure.prod μ) := inferInstance
    let g := WhiteSmoothedPath.direction μ p k.measurable k.symmetric k.chapman B hB r C hC d
      (T : ℝ) (ε : ℝ) hT (NNReal.coe_pos.mpr hε)
    have hkernel := WhiteWickHeatIdentification.positive_order μ p k s P B hB hp hlaw
      ℱ hadapt hsmp r C hu hr hC β u₀ h₀ hb h₀n T hT x hstart ε hε n
    change inner ℝ (Diag (n + 1) H) (S ε (n + 1) (Kern (n + 1))) = _
    rw [real_inner_comm, ← hkernel]
    change inner ℝ (GivenWickKernelAverage.kernel (P x) (β • g) w (n + 1)) (Diag (n + 1) H) = _
    rw [GivenWickCoefficientPairing.inner_kernel (P x) (β • g)
      (WhiteRegularizedWick.stronglyMeasurable_scaled_direction μ p k B hB r C hC d T hT ε
        (NNReal.coe_pos.mpr hε) β) _
      (WhiteRegularizedWick.norm_scaled_direction μ p k B hB r C hC d T hT ε
        (NNReal.coe_pos.mpr hε) β) w hBmem]
    apply integral_congr_ae
    apply ae_of_all
    intro a
    change w a * (inner ℝ H (β • g a)) ^ (n + 1) / (n + 1).factorial = _
    rw [real_inner_smul_right,
      WhitePathTestPairing.inner_path μ p k.measurable k.symmetric k.chapman B hB r C hC d
        T hT ε (NNReal.coe_pos.mpr hε) ψ hL a]
  change inner ℝ (Kern (n + 1)) (Diag (n + 1) H) = _
  rw [real_inner_comm]
  exact tendsto_nhds_unique hLeft (hRight.congr' hEq.symm)

include s hB hp hlaw hadapt hsmp h₀n hstart hψ hM hbψ in
/-- At every positive order the original tensor pairs with the exact
chronological Brownian coefficient. -/
theorem pair_ordered (n : ℕ) :
    inner ℝ (Kern (n + 1)) (Diag (n + 1) H) =
      β ^ (n + 1) * (∫ a, u₀ (B T a) * GaussianOrderedOccupation.ordered B ψ T n a ∂P x) := by
  have hbound : MemLp (fun y ↦ |ψ y|) ∞ μ :=
    memLp_top_of_bound hψ.norm.aestronglyMeasurable M (ae_of_all μ (fun y ↦ by
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
      exact hbψ y))
  exact (pair_power μ p k s P B hB hp hlaw ℱ hadapt hsmp r C hu hr hC β
    u₀ h₀ hb h₀n T hT x hstart ψ hψ hL M hM hbψ n).trans
    (GaussianOrderedOccupation.expectation_eq μ p k (P x) x B hB (fun t ht ↦ hlaw t ht x)
      ψ (fun y ↦ |ψ y|) hψ hbound (ae_of_all μ (fun y ↦ by
        simp only [Real.norm_eq_abs, abs_abs, le_refl])) T u₀ β n).symm

end BCCK.WhiteGaussianCoefficients
