module
public import BCCK.WhiteWickNonneg
public import BCCK.GivenWickAveragePairing
public import BCCK.WhitePathTestPairing
public import BCCK.WhiteOccupationHeatLimit

/-! # Exact original white Gaussian testing identity by the actual L² limit -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteGaussianPairing

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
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
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) (hstart : ∀ᵐ ω ∂P x, B 0 ω = x)

variable (ψ : X → ℝ) (hψ : Measurable ψ) (hL : MemLp ψ 2 μ)
  (M : ℝ) (hM : 0 ≤ M) (hbψ : ∀ y, ‖ψ y‖ ≤ M)

local notation "d" => fun t ht x ↦ hu t ht x x
local notation "H" => ElementaryTemporalIntegral.interval 0 T (hL.toLp ψ)
local notation "Z" => PAM.GaussianWickExponential.hilbert D.isometry
local notation "WH" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D) H
local notation "U" => WhiteSourceChaosSum.value μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb D basis (T : ℝ) hT x
local notation "V" => WhiteHeatChaosSmoothing.value μ p k s r C hu hr hC β u₀ h₀ hb D basis (T : ℝ) hT x
local notation "w" => u₀ ∘ B T

omit [ν.IsComplete] in
include hB hT h₀ hb hlaw in
/-- At positive regularization, the original weighted pairing gives a literal heat-smoothed occupation. -/
theorem regularized (ε : ℝ≥0) (hε : 0 < ε) :
    let L := WhiteRegularizedWick.value μ p k (P x) B hB r C hC d
      T hT ε (NNReal.coe_pos.mpr hε) u₀ D β
    (∫ ω, L ω*Z H ω ∂ν) = ∫ a, w a*Real.exp
      (β*∫ s in Ioo (0:ℝ) T, HeatInitialProfile.value μ p ψ ε (B s.toNNReal a)) ∂P x := by
  let : IsSeparable (TemporalNoise.timeMeasure.prod μ) := inferInstance
  let g := WhiteSmoothedPath.direction μ p k.measurable k.symmetric k.chapman B hB r C hC d
    (T:ℝ) (ε:ℝ) hT (NNReal.coe_pos.mpr hε)
  have hm := WhiteRegularizedWick.stronglyMeasurable_scaled_direction μ p k B hB r C hC d T hT
    (ε:ℝ) (NNReal.coe_pos.mpr hε) β
  have hv := WhiteRegularizedWick.norm_scaled_direction μ p k B hB r C hC d T hT
    (ε:ℝ) (NNReal.coe_pos.mpr hε) β
  have hw := WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x
    (hlaw T (NNReal.coe_pos.mp hT) x) u₀ h₀ hb
  change (∫ ω, GivenWickAverage.average D (P x) (β • g) w ω*Z H ω ∂ν) = _
  rw [GivenWickAveragePairing.integral_eq D (P x) (β • g) w hm _ hv hw H]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  change w a * Real.exp (inner ℝ H (β • g a)) = _
  rw [real_inner_smul_right,
    WhitePathTestPairing.inner_path μ p k.measurable k.symmetric k.chapman B hB r C hC d
      T hT (ε:ℝ) (NNReal.coe_pos.mpr hε) ψ hL a]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] [ν.IsComplete] in
theorem integral_pair (f : Lp ℝ 2 ν) :
    (∫ ω, f ω*Z H ω ∂ν) = inner ℝ WH f := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) H]
    with ω hω
  rw [hω,mul_comm]

include s hB hp hlaw hadapt hsmp h₀n hstart hψ hM hbψ in
/-- The literal original white chaos value paired with the compensated test equals the
original starting-law exponential occupation expectation. -/
theorem integral_eq :
    (∫ ω, U ω*Z H ω ∂ν) =
      ∫ a, w a*Real.exp (β*∫ s in Ioo (0:ℝ) T, ψ (B s.toNNReal a)) ∂P x := by
  have hV := (WhiteHeatChaosSmoothing.tendsto_zero μ p k s r C hu hr hC β u₀ h₀ hb
    D basis (T:ℝ) hT x).mono_left (show 𝓝[>] (0:ℝ≥0) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  let L := innerSL ℝ WH
  have hL' := (L.continuous.tendsto U).comp hV
  have he := WhiteOccupationHeatLimit.tendsto_tilt μ p k s (P x) B hB x (fun t ht ↦ hlaw t ht x)
    ψ hψ hL M hM hbψ w
    (WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x (hlaw T (NNReal.coe_pos.mp hT) x)
      u₀ h₀ hb) T β
  have hEvent : (fun ε ↦ L (V ε)) =ᶠ[𝓝[>] (0:ℝ≥0)] fun ε ↦
      ∫ a, w a*Real.exp (β*∫ s in Ioo (0:ℝ) T, HeatInitialProfile.value μ p ψ ε (B s.toNNReal a)) ∂P x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change inner ℝ WH (V ε) = _
    rw [← integral_pair μ D T ψ hL,
      ← WhiteWickNonneg.regularized_eq μ p k s P B hB hp hlaw ℱ hadapt hsmp r C hu hr hC β
        u₀ h₀ hb h₀n D basis T hT x hstart ε hε]
    exact regularized μ p k P B hB hlaw r C hu hC β u₀ h₀ hb D T hT x ψ hL ε hε
  rw [integral_pair μ D T ψ hL]
  exact tendsto_nhds_unique (show Tendsto (fun ε ↦ L (V ε)) _ (𝓝 (L U)) from hL') (he.congr' hEvent.symm)
end BCCK.WhiteGaussianPairing
