module
public import BCCK.RieszWickNonneg
public import BCCK.GivenWickAveragePairing
public import BCCK.RieszPathTestPairing
public import BCCK.BoundedOccupationHeatLimit

/-! # Exact original positive-order Gaussian testing identity through smoothed occupations -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RieszGaussianPairing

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

local notation "G" => RieszKernel.kernel (2*γ) p
local notation "V" => AdmissiblePotential.potential μ G (ψ : X → ℝ)
local notation "H" => ElementaryTemporalIntegral.interval 0 T (RieszSobolev.embed μ γ p k.measurable ψ)
local notation "Z" => PAM.GaussianWickExponential.hilbert D.isometry
local notation "WH" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D) H
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β T hT x
local notation "U" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x
local notation "S" => RieszHeatSmoothing.symmetric μ γ p k r C hu
local notation "L" => WienerSmoothingLimit.value D basis S K
local notation "w" => u₀ ∘ B T
local notation "hcont" => RieszWickChainComparison.continuous_positive p hp

omit [ν.IsComplete] in
include hB hT h₀ hb hlaw in
/-- At strictly positive smoothing, the actual original pairing is the heat-smoothed potential tilt. -/
theorem regularized (ε : ℝ≥0) (hε : 0 < ε) :
    let F := RieszRegularizedWick.value μ p k hcont (P x) B hB r C hC hu γ hγ hγr T ε
      (NNReal.coe_pos.mpr hε) u₀ β D
    (∫ ω, F ω*Z H ω ∂ν) = ∫ a, w a*Real.exp
      (β*∫ s in Ioo (0:ℝ) T, HeatInitialProfile.value μ p V ε (B s.toNNReal a)) ∂P x := by
  let : IsSeparable (TemporalNoise.timeMeasure.prod μ) := inferInstance
  let g := RieszSmoothedPath.direction μ p k hcont r C hC hu γ hγ hγr B hB (T:ℝ) (ε:ℝ)
    (NNReal.coe_pos.mpr hε)
  have hm := RieszRegularizedWick.stronglyMeasurable_scaled_direction μ p k hcont B hB r C hC hu
    γ hγ hγr T (ε:ℝ) (NNReal.coe_pos.mpr hε) β
  have hv := RieszRegularizedWick.norm_scaled_direction μ p k hcont B hB r C hC hu γ hγ hγr
    T hT (ε:ℝ) (NNReal.coe_pos.mpr hε) β
  have hw := WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x
    (hlaw T (NNReal.coe_pos.mp hT) x) u₀ h₀ hb
  change (∫ ω, GivenWickAverage.average D (P x) (β • g) w ω*Z H ω ∂ν) = _
  rw [GivenWickAveragePairing.integral_eq D (P x) (β • g) w hm _ hv hw H]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  change w a * Real.exp (inner ℝ H (β • g a)) = _
  rw [real_inner_smul_right,RieszPathTestPairing.inner_path μ p k hcont r C hC hu γ hγ hγr B hB
    T (ε:ℝ) (NNReal.coe_pos.mpr hε) ψ a]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [ν.IsComplete] in
theorem integral_pair (f : Lp ℝ 2 ν) :
    (∫ ω, f ω*Z H ω ∂ν) = inner ℝ WH f := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) H]
    with ω hω
  rw [hω,mul_comm]

include s hp hB hlaw hadapt hsmp h₀n hβ hstart hM hbψ in
/-- The original positive-order chaos field paired with the original test equals
the true diffusion tilt through the source pointwise bounded signed potential. -/
theorem integral_eq :
    (∫ ω, U ω*Z H ω ∂ν) =
      ∫ a, w a*Real.exp (β*∫ s in Ioo (0:ℝ) T, V (B s.toNNReal a)) ∂P x := by
  have hs := WienerSmoothingLimit.continuous_value D basis S K
    (RieszHeatSmoothing.norm_symmetric_le μ γ p k r C hu)
    (RieszHeatSmoothing.continuous_symmetric μ γ p k s r C hu)
    (ColoredSourceChaosSum.summable_norm μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x)
  have hfix (n : ℕ) : S 0 n (K n) = K n := congrArg (fun op ↦ op (K n))
    (RieszHeatSmoothing.symmetric_zero μ γ p k r C hu n)
  have hzero : L 0 = U := WienerSmoothingLimit.value_eq D basis S K 0 hfix
  have hV : Tendsto L (𝓝[>] (0:ℝ≥0)) (𝓝 U) := by
    rw [← hzero]
    exact (hs.tendsto 0).mono_left nhdsWithin_le_nhds
  let Ctest := innerSL ℝ WH
  have hTest := (Ctest.continuous.tendsto U).comp hV
  have hVm : Measurable V := RieszTestHeatPairing.measurable_potential μ p k γ ψ
  have hVb (y : X) : ‖V y‖ ≤ M := (RieszTestHeatPairing.potential_bounds μ p k γ ψ M hM hbψ y).2
  have he := BoundedOccupationHeatLimit.tendsto_tilt μ p k s hp (P x) B hB x (fun t ht ↦ hlaw t ht x)
    V hVm M hM hVb w
    (WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x (hlaw T (NNReal.coe_pos.mp hT) x)
      u₀ h₀ hb) T β
  have hEvent : (fun ε ↦ Ctest (L ε)) =ᶠ[𝓝[>] (0:ℝ≥0)] fun ε ↦
      ∫ a, w a*Real.exp (β*∫ s in Ioo (0:ℝ) T, HeatInitialProfile.value μ p V ε (B s.toNNReal a)) ∂P x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change inner ℝ WH (L ε) = _
    rw [← integral_pair μ p k γ T D ψ,
      ← RieszWickNonneg.regularized_eq μ p k hp r C hC hu γ hγ hγr hD P B hB hlaw ℱ hadapt hsmp
        u₀ h₀ hb h₀n β hβ T hT x hstart D basis ε hε]
    exact regularized μ p k hp r C hC hu γ hγ hγr P B hB hlaw u₀ h₀ hb β T hT x D ψ ε hε
  rw [integral_pair μ p k γ T D ψ]
  exact tendsto_nhds_unique (show Tendsto (fun ε ↦ Ctest (L ε)) _ (𝓝 (Ctest U)) from hTest)
    (he.congr' hEvent.symm)
end BCCK.RieszGaussianPairing
