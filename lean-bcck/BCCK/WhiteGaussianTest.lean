module
public import BCCK.WhiteGaussianPairing
public import BCCK.GaussianTestCost
public import BCCK.WhiteChaosHigherMoments

/-! # Exact bounded-Borel Gaussian test on the original white mild equation -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteGaussianTest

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

include s hB hp hlaw hadapt hsmp h₀n hstart hψ hM hbψ hT hb r C hu hr hC h₀ in
/-- Every original white mild solution obeys the source Gaussian-testing lower bound
for each real order greater than one and each bounded Borel white test. -/
theorem lower (v : WhiteMildCompetitor.Solution μ p k.measurable D basis u₀ β) (q : ℝ) (hq : 1 < q) :
    Real.exp (-((T:ℝ)*‖hL.toLp ψ‖^2/(2*(q-1)))) *
      (∫ a, u₀ (B T a)*Real.exp (β*∫ s in Ioo (0:ℝ) T, ψ (B s.toNNReal a)) ∂P x) ≤
        lpNorm (fun ω ↦ v.value ((T,x),ω)) (ENNReal.ofReal q) ν := by
  let : IsProbabilityMeasure ν := D.gaussian.isProbabilityMeasure
  let q' := max 2 q
  have hq' : 2 ≤ q' := le_max_left _ _
  have hq'' : 0 < q'-1 := by linarith
  obtain ⟨ρ,hρ,hδ⟩ := WhiteHeatDamping.exists_damping r C β (q'-1)⁻¹ hr (inv_pos.mpr hq'')
  have hratio : (q'-1)*(β^2*WhiteHeatChainEnergy.lagConstant r C ρ) < 1 := by
    have h := mul_lt_mul_of_pos_left hδ hq''
    rwa [mul_inv_cancel₀ hq''.ne'] at h
  have hMp := (WhiteChaosHigherMoments.solution_lpNorm_le μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C d hr hC β u₀ h₀ hb D basis v q' hq' ρ (zero_lt_one.trans_le hρ) hratio T hT x).1
  have hMpv : MemLp (fun ω ↦ v.value ((T,x),ω)) (ENNReal.ofReal q) ν :=
    hMp.mono_exponent (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hPos := WhiteWickNonneg.solution_ae_nonneg μ p k s P B hB hp hlaw ℱ hadapt hsmp
    r C hu hr hC β u₀ h₀ hb h₀n D basis T hT x hstart v
  have h := GaussianTestCost.lower D (fun ω ↦ v.value ((T,x),ω)) H q hq hMpv hPos
  have he := (WhiteMildCompetitor.noiseValue_ae μ p k.measurable D basis u₀ β v T x).symm
  rw [WhiteMildChaosCoefficients.noiseValue_eq μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C d hr hC β u₀ h₀ hb D basis v T hT x] at he
  rw [integral_congr_ae (he.mono (fun ω hω ↦ congrArg (· * Z H ω) hω)),
    WhiteGaussianPairing.integral_eq μ p k s P B hB hp hlaw ℱ hadapt hsmp r C hu hr hC β
      u₀ h₀ hb h₀n D basis T hT x hstart ψ hψ hL M hM hbψ,
    WhitePathTestPairing.norm_test_sq μ T ψ hL] at h
  exact h
end BCCK.WhiteGaussianTest
