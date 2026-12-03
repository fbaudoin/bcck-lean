module

public import BCCK.RieszWickNonneg
public import BCCK.ColoredChaosCoupling
public import BCCK.GivenGaussianPositivity
public import BCCK.WhiteMildMean
public import BCCK.ColoredChaosJointField

/-! # Strict positive-time positivity of the original colored heat-chaos sum -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.RieszWickPos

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


variable (hpos : ∀ t > 0, ∀ x y, 0 < p t x y) (hne : ¬ u₀ =ᵐ[μ] 0)

local notation "Hγ" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "K" => fun b ↦ ColoredSourceChaosSum.kernels μ p k r C hu
  γ hγ hγr hC hD u₀ h₀ hb b T hT x
local notation "U" => fun b ↦ ColoredSourceChaosSum.value μ p k r C hu
  γ hγ hγr hC hD u₀ h₀ hb b D basis T hT x
local notation "N" => FiniteWienerPolynomials.NoiseL2 D

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem chaos_mem_noise : U β ∈ N := by
  have hc : IsClosed (N : Set (Lp ℝ 2 ν)) :=
    isClosed_aestronglyMeasurable (GivenNoiseSigma.sourceSigma_le D)
  apply hc.mem_of_tendsto (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr
    hC hD u₀ h₀ hb β D basis T hT x)
  apply Eventually.of_forall
  intro F
  apply (N).sum_mem
  intro n _
  exact (FiniteWienerPolynomials.gradeIntegral D basis n (K β n)).property

set_option maxHeartbeats 850000 in
include s hB hp hlaw hadapt hsmp h₀n hβ hstart hpos hne in
theorem chaos_ae_pos : ∀ᵐ ω ∂ν, 0 < U β ω := by
  let τ : ℝ≥0 := 1
  let b := β * Real.exp (τ : ℝ)
  have hmem : U b ∈ N := chaos_mem_noise μ p k r C hC hu γ hγ hγr hD
    u₀ h₀ hb b T hT x D basis
  let F : N := ⟨U b, hmem⟩
  have hF : 0 ≤ᵐ[ν] (F.val : Ω → ℝ) :=
    RieszWickNonneg.chaos_ae_nonneg μ p k hp s r C hC hu γ hγ hγr hD
      P B hB hlaw ℱ hadapt hsmp u₀ h₀ hb h₀n b (mul_nonneg hβ (Real.exp_pos _).le)
      T hT x hstart D basis
  have hmean : 0 < ∫ ω, U b ω ∂ν := by
    rw [ColoredSourceChaosSum.expectation_value]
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
  let : TopologicalSpace.SeparableSpace Hγ :=
    (RieszSobolev.realization μ γ p k.measurable).isometry.isEmbedding.separableSpace
  have he := GivenGaussianPositivity.damping_pos D basis τ (by norm_num [τ]) F hF hF0
  have hDamp := ColoredChaosCoupling.damping_amplified μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb T hT x D basis β τ
  change ∀ᵐ ω ∂ν, 0 < PAM.WienerDamping.damping
    (HilbertNoisePresentation.unitMass (H := Hγ)) D.indexedNoise τ (U b) ω at he
  rw [hDamp] at he
  exact he

include s hB hp hlaw hadapt hsmp h₀n hβ hT hstart hpos hne in
theorem joint_field_ae_pos :
    ∀ᵐ ω ∂ν, 0 < ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis ((T,x),ω) := by
  filter_upwards [ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis T hT x,
    chaos_ae_pos μ p k hp s r C hC hu γ hγ hγr hD P B hB hlaw ℱ hadapt hsmp
      u₀ h₀ hb h₀n β hβ T hT x hstart D basis hpos hne] with ω he hn
  exact he.symm ▸ hn

end BCCK.RieszWickPos
