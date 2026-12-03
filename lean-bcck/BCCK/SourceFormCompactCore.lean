module
public import BCCK.SourceClosedFormAssociation
public import BCCK.OriginalCompactCore
/-! # The honest original form's compact interior core and its energy closure

The onto original-form identification sends the constructed compact interior
heat-energy core to exactly those original form vectors with a literal
continuous compact interior representative. Its image closure is exactly the
same form-norm closure. No capacity or converse killed-domain claim is made.
-/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceFormCompactCore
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
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s

variable (z : X) (R : ℝ)
local notation "D" => OriginalCompactCore.core μ p hp hn hmass hsym r C hu s z R
local notation "L" => SourceClosedFormAssociation.identification μ p hp hn hmass hsym r C hu s j hassoc

/-- Literal continuous compact interior representatives in the original form space. -/
def Property (v : V) : Prop := ∃ A : Set X, IsCompact A ∧ A ⊆ Metric.ball z R ∧
  ∃ f : X → ℝ, Continuous f ∧ ∃ hf : MemLp f 2 μ,
    (∀ x, x ∉ A → f x = 0) ∧ j v = hf.toLp f

/-- The actual image core, proved below to have exactly its honest representative condition. -/
def core : Submodule ℝ V := Submodule.map (L).toLinearMap (D)

include hj in
/-- Membership is exactly the given form vector's compact-continuous interior condition. -/
theorem mem_core_iff (v : V) :
    v ∈ core μ p hp hn hmass hsym r C hu s j hassoc z R ↔
      Property μ j z R v := by
  constructor
  · rintro ⟨u,hmem,rfl⟩
    change OriginalCompactCore.Property μ p hp hn hmass hsym r C hu s z R u at hmem
    obtain ⟨A,hAc,hAb,f,hfc,hf,hfz,hfr⟩ := hmem
    refine ⟨A,hAc,hAb,f,hfc,hf,hfz,?_⟩
    change j (L u) = hf.toLp f
    rw [SourceClosedFormAssociation.identification_ambient]
    exact hfr
  · intro hv
    obtain ⟨u,rfl⟩ := SourceClosedFormAssociation.surjective_identification
      μ p hp hn hmass hsym r C hu s j hj hassoc v
    refine ⟨u,?_,rfl⟩
    obtain ⟨A,hAc,hAb,f,hfc,hf,hfz,hfr⟩ := hv
    refine ⟨A,hAc,hAb,f,hfc,hf,hfz,?_⟩
    rw [SourceClosedFormAssociation.identification_ambient] at hfr
    exact hfr

/-- The true form-norm closures correspond through the actual isometry. -/
theorem closure_iff (u : F) :
    L u ∈ (core μ p hp hn hmass hsym r C hu s j hassoc z R).topologicalClosure ↔
      u ∈ (D).topologicalClosure := by
  have he := (L).isometry.isEmbedding.closure_eq_preimage_closure_image (D : Set F)
  change L u ∈ closure (L '' (D : Set F)) ↔ u ∈ closure (D : Set F)
  exact (Set.ext_iff.mp he u).symm
end BCCK.SourceFormCompactCore
