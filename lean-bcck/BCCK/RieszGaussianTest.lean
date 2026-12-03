module
public import BCCK.RieszGaussianPairing
public import BCCK.GaussianTestCost
public import BCCK.ColoredChaosJointField
public import BCCK.ColoredChaosHigherMoments

/-! # The original positive-order Gaussian-test inequality for every real order greater than one -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RieszGaussianTest

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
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
  {ν : Measure Ω} [ν.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

variable (ψ : RieszSobolev.TestSpace μ γ p k.measurable)
  (M : ℝ) (hM : 0 ≤ M)
  (hbψ : ∀ y, AdmissibleTests.absolutePotential μ (RieszKernel.kernel (2*γ) p)
    (ψ : X → ℝ) y ≤ ENNReal.ofReal M)

local notation "E" => RieszSobolev.embed μ γ p k.measurable ψ
local notation "V" => AdmissiblePotential.potential μ (RieszKernel.kernel (2*γ) p) (ψ : X → ℝ)
local notation "H" => ElementaryTemporalIntegral.interval 0 T E
local notation "Z" => PAM.GaussianWickExponential.hilbert D.isometry
local notation "U" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x
local notation "W" => ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

include s hp hB hlaw hadapt hsmp h₀n hβ hstart hM hbψ hT in
/-- Exact original positive-order Gaussian-test lower bound for the original constructed
solution, with the literal source admissible covariance test and bounded absolute potential. -/
theorem lower (q : ℝ) (hq : 1 < q) :
    Real.exp (-((T:ℝ)*‖E‖^2/(2*(q-1)))) *
      (∫ a, u₀ (B T a)*Real.exp (β*∫ s in Ioo (0:ℝ) T, V (B s.toNNReal a)) ∂P x) ≤
        lpNorm (fun ω ↦ W (((T:ℝ),x),ω)) (ENNReal.ofReal q) ν := by
  let : IsProbabilityMeasure ν := D.gaussian.isProbabilityMeasure
  let q' := max 2 q
  have hq' : 2 ≤ q' := le_max_left _ _
  let ρ := ColoredChaosHigherMoments.critical γ r C β q' + 1
  have hρ : ColoredChaosHigherMoments.critical γ r C β q' < ρ := by dsimp only [ρ]; linarith
  have hρ0 := (ColoredChaosHigherMoments.critical_nonneg γ r C β q' hq' hγ hγr hC hD).trans_lt hρ
  have hratio := (ColoredChaosHigherMoments.ratio_lt_one_iff γ r C β q' ρ hq' hρ0 hγ hγr hC hD).mpr hρ
  have hMp := (ColoredChaosHigherMoments.lpNorm_value_le μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis q' hq' ρ hρ0 hratio T hT x).1
  have hpq : MemLp U (ENNReal.ofReal q) ν := hMp.mono_exponent (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hPos := RieszWickNonneg.chaos_ae_nonneg μ p k hp s r C hC hu γ hγ hγr hD P B hB hlaw ℱ hadapt hsmp
    u₀ h₀ hb h₀n β hβ T hT x hstart D basis
  have h := GaussianTestCost.lower D U H q hq hpq hPos
  rw [RieszGaussianPairing.integral_eq μ p k hp s r C hC hu γ hγ hγr hD P B hB hlaw ℱ hadapt hsmp
    u₀ h₀ hb h₀n β hβ T hT x hstart D basis ψ M hM hbψ,
    RieszPathTestPairing.norm_test_sq μ p k γ T ψ] at h
  have hv := ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x
  have hNorm := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := ENNReal.ofReal q) hv)
  simp only [toReal_eLpNorm] at hNorm
  rwa [hNorm]
end BCCK.RieszGaussianTest
