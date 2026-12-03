module

public import BCCK.RieszGaussianPairing
public import BCCK.GaussianPathPowerHeatLimit
public import BCCK.RieszGaussianRegularizedPair
public import BCCK.GaussianCoefficientLimit
public import BCCK.SourceGaussianOrderedFubini

/-! # The original Gaussian test coefficient equals the exact Brownian occupation power -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.RieszGaussianCoefficients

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

include s hB hp hlaw hadapt hsmp h₀n hβ hstart hM hbψ in
/-- The original positive-order pairing uses the actual signed covariance
potential integrated along the original path law. -/
theorem pair_power (n : ℕ) :
    inner ℝ (Kern (n + 1)) (Diag (n + 1) H) =
      ∫ a, GaussianOccupationMajorant.term B u₀ V T β (n + 1) a ∂P x := by
  let f : ℝ≥0 → HilbertWienerTransport.Kernel (RieszSobolev.Sobolev μ γ p k.measurable) (n + 1) :=
    fun ε ↦ S ε (n + 1) (Kern (n + 1))
  have hf : Continuous f := RieszHeatSmoothing.continuous_symmetric μ γ p k s r C hu
    (n + 1) (Kern (n + 1))
  have hzero : f 0 = Kern (n + 1) :=
    congrArg (fun op : HilbertWienerTransport.Kernel (RieszSobolev.Sobolev μ γ p k.measurable) (n + 1)
      →L[ℝ] HilbertWienerTransport.Kernel (RieszSobolev.Sobolev μ γ p k.measurable) (n + 1) ↦
        op (Kern (n + 1))) (RieszHeatSmoothing.symmetric_zero μ γ p k r C hu (n + 1))
  have hBmem := WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x
    (hlaw T (NNReal.coe_pos.mp hT) x) u₀ h₀ hb
  have hm := RieszTestHeatPairing.measurable_potential μ p k γ ψ
  have hbound (y : X) : ‖V y‖ ≤ M := (RieszTestHeatPairing.potential_bounds μ p k γ ψ M hM hbψ y).2
  have hRight := GaussianPathPowerHeatLimit.of_marginals μ p k (P x) B hB V hm M hM hbound
    w hBmem T β (n + 1)
    (BoundedHeatMarginalApproximation.tendsto_average μ p k s hp (P x) B hB x
      (fun t ht ↦ hlaw t ht x) V hm M hM hbound)
  apply GaussianCoefficientLimit.inner_eq f hf (Kern (n + 1)) (Diag (n + 1) H) hzero _ _ hRight
  intro ε hε
  exact RieszGaussianRegularizedPair.regularized_pair μ p k hp r C hC hu γ hγ hγr hD
    P B hB hlaw ℱ hadapt hsmp u₀ h₀ hb h₀n β hβ T hT x hstart ψ n ε hε

local notation "Aabs" => fun y ↦ ENNReal.toReal (AdmissibleTests.absolutePotential μ G (ψ : X → ℝ) y)

include s hB hp hlaw hadapt hsmp h₀n hβ hstart hM hbψ in
/-- At each positive order the original positive-color kernel pairs with
the ordered product of its actual signed covariance potential. -/
theorem pair_ordered (n : ℕ) :
    inner ℝ (Kern (n + 1)) (Diag (n + 1) H) =
      β ^ (n + 1) * (∫ a, u₀ (B T a) * GaussianOrderedOccupation.ordered B V T n a ∂P x) := by
  have hm := RieszTestHeatPairing.measurable_potential μ p k γ ψ
  have hbound := SourceGaussianOrderedFubini.absolute_memLp μ p k γ ψ M hM hbψ
  have hdom := ae_of_all μ (SourceGaussianOrderedFubini.norm_potential_le μ p k γ ψ M hbψ)
  exact (pair_power μ p k hp s r C hC hu γ hγ hγr hD P B hB hlaw ℱ hadapt hsmp
    u₀ h₀ hb h₀n β hβ T hT x hstart ψ M hM hbψ n).trans
    (GaussianOrderedOccupation.expectation_eq μ p k (P x) x B hB (fun t ht ↦ hlaw t ht x)
      V Aabs hm hbound hdom T u₀ β n).symm

end BCCK.RieszGaussianCoefficients
