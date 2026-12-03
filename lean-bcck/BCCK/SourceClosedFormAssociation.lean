module
public import BCCK.ClosedFormAssociation
public import BCCK.OriginalHeatEnergy

/-! # The original given weakly associated form is actual original heat energy

The extra input is the honest weak associated-generator graph of the original
form, expressed through its complete shifted-form Hilbert space and genuine
inclusion into the original L² space. The original semigroup and generator are
those already present in `SemigroupData`; no target resolvent factorization,
operator-core density, killed form, or capacity identification is supplied.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceClosedFormAssociation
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

include hassoc in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite μ] [CompleteSpace V] in
/-- The original generator graph supplies the literal actual heat right-generator contract. -/
theorem associated_graph (f a : Lp ℝ 2 μ) :
    SemigroupGeneratorGraph.HasRightDerivative s.operator f a ↔
      ClosedFormAssociation.WeakGraph j f a :=
  (s.graph f a).trans (hassoc f a)

/-- The original complete heat-energy space maps isometrically to the given form space. -/
def identification : F →ₗᵢ[ℝ] V :=
  ClosedFormAssociation.completedIsometry j s.operator s.continuous con s.comp s.zero
    (associated_graph μ p s j hassoc) sym

include hj in
/-- Every original given form vector belongs to the constructed heat-energy completion. -/
theorem surjective_identification : Function.Surjective
    (identification μ p hp hn hmass hsym r C hu s j hassoc) :=
  ClosedFormAssociation.surjective_completedIsometry j s.operator s.continuous con
    s.comp s.zero (associated_graph μ p s j hassoc) sym hj

/-- The original form identification preserves the exact original spatial L² vector. -/
theorem identification_ambient (u : F) :
    j (identification μ p hp hn hmass hsym r C hu s j hassoc u) =
      OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s u :=
  ClosedFormAssociation.completed_ambient j s.operator s.continuous con s.comp s.zero
    (associated_graph μ p s j hassoc) sym u

/-- The original form identification preserves the exact unshifted bilinear form. -/
theorem identification_energy (u v : F) :
    ClosedFormAssociation.energy j
      (identification μ p hp hn hmass hsym r C hu s j hassoc u)
      (identification μ p hp hn hmass hsym r C hu s j hassoc v) =
      OriginalHeatEnergy.energy μ p hp hn hmass hsym r C hu s u v :=
  ClosedFormAssociation.completed_energy j s.operator s.continuous con s.comp s.zero
    (associated_graph μ p s j hassoc) sym u v
end BCCK.SourceClosedFormAssociation
