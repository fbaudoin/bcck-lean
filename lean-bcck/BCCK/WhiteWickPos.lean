module

public import BCCK.WhiteWickNonneg
public import BCCK.WhiteChaosCoupling
public import BCCK.GivenGaussianPositivity
public import BCCK.WhiteMildMean

/-! # Fixed-positive-time strict positivity of the original white mild solution -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace BCCK.WhiteWickPos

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
  (hpos : ∀ t > 0, ∀ x y, 0 < p t x y) (hne : ¬ u₀ =ᵐ[μ] 0)

local notation "d" => fun t ht x ↦ hu t ht x x
local notation "K" => fun b ↦ WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC b u₀ h₀ hb (T : ℝ) hT x
local notation "U" => fun b ↦ WhiteSourceChaosSum.value μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC b u₀ h₀ hb D basis (T : ℝ) hT x
local notation "N" => FiniteWienerPolynomials.NoiseL2 D

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem chaos_mem_noise : U β ∈ N := by
  have hclosed : IsClosed (N : Set (Lp ℝ 2 ν)) :=
    isClosed_aestronglyMeasurable (GivenNoiseSigma.sourceSigma_le D)
  apply hclosed.mem_of_tendsto (WhiteSourceChaosSum.hasSum_value μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C d hr hC β u₀ h₀ hb D basis T hT x)
  apply Eventually.of_forall
  intro F
  apply (N).sum_mem
  intro n _
  exact (FiniteWienerPolynomials.gradeIntegral D basis n (K β n)).property

include s hB hp hlaw hadapt hsmp h₀n hstart hpos hne in
theorem chaos_ae_pos : ∀ᵐ ω ∂ν, 0 < U β ω := by
  let τ : ℝ≥0 := 1
  let b := β * Real.exp (τ : ℝ)
  let F : N := ⟨U b, chaos_mem_noise μ p k r C hu hr hC b u₀ h₀ hb D basis T hT x⟩
  have hF : 0 ≤ᵐ[ν] (F.val : Ω → ℝ) :=
    WhiteWickNonneg.chaos_ae_nonneg μ p k s P B hB hp hlaw ℱ hadapt hsmp
      r C hu hr hC b u₀ h₀ hb h₀n D basis T hT x hstart
  have hmean : 0 < ∫ ω, U b ω ∂ν := by
    rw [WhiteSourceChaosSum.expectation_value]
    exact WhiteMildMean.heat_mean_pos μ p k.mass hpos u₀ hb h₀n hne T hT x
  have hF0 : F ≠ 0 := by
    intro he
    have hb0 : U b = 0 := congrArg Subtype.val he
    have hzero : (U b : Ω → ℝ) =ᵐ[ν] 0 := hb0 ▸ Lp.coeFn_zero _ _ _
    rw [integral_congr_ae hzero] at hmean
    change 0 < ∫ _ω, (0 : ℝ) ∂ν at hmean
    rw [integral_zero] at hmean
    exact (lt_irrefl 0) hmean
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := inferInstance
  have he := GivenGaussianPositivity.damping_pos D basis τ (by norm_num [τ]) F hF hF0
  have hD := WhiteChaosCoupling.damping_amplified p μ k r C d hr hC u₀ h₀ hb
    T hT x D basis β τ
  change ∀ᵐ ω ∂ν, 0 < PAM.WienerDamping.damping
    (HilbertNoisePresentation.unitMass (H := Lp ℝ 2 μ)) D.indexedNoise τ (U b) ω at he
  rw [hD] at he
  exact he

include s hB hp hlaw hadapt hsmp r C hu hr hC h₀ hb h₀n hT hstart hpos hne in
theorem solution_ae_pos (v : WhiteMildCompetitor.Solution μ p k.measurable D basis u₀ β) :
    ∀ᵐ ω ∂ν, 0 < v.value ((T,x),ω) := by
  let v' := WhiteMildWellposedness.constructed μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C d hr hC β u₀ h₀ hb D basis
  have hv := WhiteMildChaosCoefficients.unique μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C d hr hC β u₀ h₀ hb D basis v v' T x
  have hfield : (fun ω ↦ v'.value ((T,x),ω)) =ᵐ[ν] U β :=
    WhiteChaosJointField.field_ae μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C d hr hC β u₀ h₀ hb D basis T hT x
  filter_upwards [hv.trans hfield, chaos_ae_pos μ p k s P B hB hp hlaw ℱ hadapt hsmp
    r C hu hr hC β u₀ h₀ hb h₀n D basis T hT x hstart hpos hne] with ω he hn
  exact he.symm ▸ hn

end BCCK.WhiteWickPos
