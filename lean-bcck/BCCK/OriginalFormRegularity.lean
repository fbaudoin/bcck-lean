module
public import BCCK.OriginalFormQuasiContinuity
public import BCCK.FastDenseApproximation
public import BCCK.FastContinuousSequence
public import BCCK.NestedL2Sections
/-! # Dense continuous original-form cores yield quasi-continuous versions

A genuine dense core in the original shifted-form topology supplies an actual
fast approximating sequence. The proved capacity-tail construction then yields
a same-L² version continuous outside arbitrarily small open capacity covers.
The density input is the honest regularity seam, not an inferred support rule.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormRegularity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s

/-- The actual continuous-representative core, in the genuine shifted-form topology. -/
def continuousCore : Set F := {u | ∃ f : X → ℝ, Continuous f ∧
  (j u : X → ℝ) =ᵐ[μ] f}

/-- Dense continuous form representatives yield an actual quasi-continuous representative. -/
theorem exists_version
    (hD : Dense (continuousCore μ p hp hn hmass hsym r C hu s)) (u : F) :
    ∃ g : X → ℝ, g =ᵐ[μ] (j u : X → ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
        OriginalFormCapacity.capacity μ p hp hn hmass hsym r C hu s U ≤
          ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ := by
  obtain ⟨v,hv,hlim,hfast⟩ := FastDenseApproximation.exists_sequence
    (continuousCore μ p hp hn hmass hsym r C hu s) hD u
  choose f hf hrep using hv
  refine ⟨FastContinuousSequence.value f,?_,?_⟩
  · exact OriginalFormQuasiContinuity.representative μ p hp hn hmass hsym r C hu s
      v f hf hrep hfast u hlim
  · exact OriginalFormQuasiContinuity.small_open_continuity
      μ p hp hn hmass hsym r C hu s v f hf hrep hfast
end BCCK.OriginalFormRegularity
