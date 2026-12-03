module
public import BCCK.OriginalFormRegularity
public import BCCK.OriginalHeatEnergy

/-! # Quasi-continuous representatives of the honest original regular form

The proved same-L² original form identification transports fast approximants
and genuine variational capacity. Actual density of continuous compact form
representatives supplies the regularity seam. No polar hitting correspondence
or quasi-everywhere killed-boundary assertion is assumed or concluded.
-/

@[expose] public section
open MeasureTheory UniformSpace Set Filter
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceFormQuasiContinuity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective j)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph j f a)
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s


local notation "L" => SourceClosedFormAssociation.identification
  μ p hp hn hmass hsym r C hu s j hassoc
local notation "ι" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s

/-- Continuous representatives in the genuine given shifted-form space. -/
def continuousCore : Set V := {u | ∃ f : X → ℝ, Continuous f ∧
  (j u : X → ℝ) =ᵐ[μ] f}

include hp hn hmass hsym hu hj hassoc in
/-- Genuine dense original form representatives have same-vector quasi-continuous versions. -/
theorem exists_version (hD : Dense (continuousCore μ j)) (u : V) :
    ∃ g : X → ℝ, g =ᵐ[μ] (j u : X → ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
        FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ := by
  have hs := SourceClosedFormAssociation.surjective_identification
    μ p hp hn hmass hsym r C hu s j hj hassoc
  obtain ⟨a,ha⟩ := hs u
  obtain ⟨v,hv,hlim,hfast⟩ := FastDenseApproximation.exists_sequence
    (continuousCore μ j) hD u
  choose w hw using fun n ↦ hs (v n)
  choose f hf hrep using hv
  have hrep' (n : ℕ) : (ι (w n) : X → ℝ) =ᵐ[μ] f n := by
    rw [← SourceClosedFormAssociation.identification_ambient
      μ p hp hn hmass hsym r C hu s j hassoc,hw]
    exact hrep n
  have hnorm (n : ℕ) : ‖w n-a‖ = ‖v n-u‖ := by
    rw [← (L).norm_map,map_sub,hw,ha]
  have hconv : Tendsto w atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hnorm] using tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hsum : Summable (fun n ↦
      (OriginalAbsoluteCapacityTest.scale n)⁻¹ * ‖w n-w (n+1)‖) := by
    have he (n : ℕ) : ‖w n-w (n+1)‖ = ‖v n-v (n+1)‖ := by
      rw [← (L).norm_map,map_sub,hw,hw]
    simpa only [he,OriginalAbsoluteCapacityTest.scale] using hfast
  refine ⟨FastContinuousSequence.value f,?_,?_⟩
  · have h := OriginalFormQuasiContinuity.representative
      μ p hp hn hmass hsym r C hu s w f hf hrep' hsum a hconv
    rwa [← SourceClosedFormAssociation.identification_ambient
      μ p hp hn hmass hsym r C hu s j hassoc,ha] at h
  · intro ε hε
    obtain ⟨U,hU,hcap,hcont⟩ := OriginalFormQuasiContinuity.small_open_continuity
      μ p hp hn hmass hsym r C hu s w f hf hrep' hsum ε hε
    refine ⟨U,hU,?_,hcont⟩
    rwa [OriginalFormCapacity.capacity_eq_given
      μ p hp hn hmass hsym r C hu s j hj hassoc] at hcap

/-- The compact continuous core occurring in the form-norm half of regularity. -/
def compactContinuousCore : Set V := {u | ∃ f : X → ℝ,
  Continuous f ∧ HasCompactSupport f ∧ (j u : X → ℝ) =ᵐ[μ] f}

include hp hn hmass hsym hu hj hassoc in
/-- Honest compact-core density is sufficient; no capacity or hitting conclusion is supplied. -/
theorem exists_version_of_compact_core
    (hD : Dense (compactContinuousCore μ j)) (u : V) :
    ∃ g : X → ℝ, g =ᵐ[μ] (j u : X → ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
        FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ := by
  apply exists_version μ p hp hn hmass hsym r C hu s j hj hassoc _ u
  apply hD.mono
  rintro v ⟨f,hf,_hcompact,hrep⟩
  exact ⟨f,hf,hrep⟩
end BCCK.SourceFormQuasiContinuity
