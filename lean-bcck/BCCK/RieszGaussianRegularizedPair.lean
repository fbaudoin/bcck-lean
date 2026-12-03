module

public import BCCK.RieszGaussianPairing
public import BCCK.GivenWickCoefficientPairing

/-! # The original Gaussian test coefficient equals the exact Brownian occupation power -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.RieszGaussianRegularizedPair

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hD : 0 < 1 + 2 * γ - r)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  (β : ℝ) (hβ : 0 ≤ β) (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (hstart : ∀ᵐ a ∂P x, B 0 a = x)

variable (ψ : RieszSobolev.TestSpace μ γ p k.measurable)
  (M : ℝ) (hM : 0 ≤ M)
  (hbψ : ∀ y, AdmissibleTests.absolutePotential μ (RieszKernel.kernel (2*γ) p)
    (ψ : X → ℝ) y ≤ ENNReal.ofReal M)

local notation "G" => RieszKernel.kernel (2*γ) p
local notation "V" => AdmissiblePotential.potential μ G (ψ : X → ℝ)
local notation "H" => ElementaryTemporalIntegral.interval 0 T (RieszSobolev.embed μ γ p k.measurable ψ)
local notation "Kern" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β T hT x
local notation "S" => RieszHeatSmoothing.symmetric μ γ p k r C hu
local notation "w" => u₀ ∘ B T
local notation "hcont" => RieszWickChainComparison.continuous_positive p hp
local notation "HSpace" => TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)
local notation "Diag" => PAM.WienerDiagonalTensor.diagonal HSpace

include hp hB hlaw hadapt hsmp h₀n hβ hstart in
/-- Exact pairing for positive spatial smoothing with the source Markov kernel. -/
theorem regularized_pair (n : ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
    inner ℝ (S ε (n + 1) (Kern (n + 1))) (Diag (n + 1) H) =
      ∫ a, w a *
        (β * ∫ t in Ioo (0 : ℝ) T, HeatInitialProfile.value μ p V ε (B t.toNNReal a)) ^ (n + 1) /
          (n + 1).factorial ∂P x := by
  let : IsSeparable (TemporalNoise.timeMeasure.prod μ) := inferInstance
  let g := RieszSmoothedPath.direction μ p k hcont r C hC hu γ hγ hγr B hB (T : ℝ) (ε : ℝ)
    (NNReal.coe_pos.mpr hε)
  have hBmem := WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x
    (hlaw T (NNReal.coe_pos.mp hT) x) u₀ h₀ hb
  have hkernel := RieszWickHeatIdentification.positive_order μ p k hp r C hC hu γ hγ hγr hD
    P B hB hlaw ℱ hadapt hsmp u₀ h₀ hb h₀n β hβ T hT x ε hε hstart n
  change inner ℝ (S ε (n + 1) (ColoredHeatKernelSymmetry.symmetricKernel μ p k.measurable
    k.nonneg k.mass k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β n T hT x))
    (Diag (n + 1) H) = _
  rw [← hkernel]
  change inner ℝ (GivenWickKernelAverage.kernel (P x) (β • g) w (n + 1)) (Diag (n + 1) H) = _
  rw [GivenWickCoefficientPairing.inner_kernel (P x) (β • g)
    (RieszRegularizedWick.stronglyMeasurable_scaled_direction μ p k hcont B hB r C hC hu γ hγ hγr T ε
      (NNReal.coe_pos.mpr hε) β) _
    (RieszRegularizedWick.norm_scaled_direction μ p k hcont B hB r C hC hu γ hγ hγr T hT ε
      (NNReal.coe_pos.mpr hε) β) w hBmem]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  change w a * (inner ℝ H (β • g a)) ^ (n + 1) / (n + 1).factorial = _
  rw [real_inner_smul_right,
    RieszPathTestPairing.inner_path μ p k hcont r C hC hu γ hγ hγr B hB
      T ε (NNReal.coe_pos.mpr hε) ψ a]

end BCCK.RieszGaussianRegularizedPair
