module

public import BCCK.SourceLocalFormClipping

/-! # The actual positive-part form test under domination by a killed form vector -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.OriginalPartPositiveTest

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [LocallyCompactSpace X]
  (μ : Measure X) [SFinite μ] [μ.IsOpenPosMeasure] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : SourceDirichletFormContract.Dirichlet μ j)
  (hReg : SourceDirichletFormContract.Regular μ j)
  (hAssoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph j f a)
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "L" => SourceClosedFormAssociation.identification μ p hp hn hmass hsym r C hu s j hAssoc
local notation "onto" => SourceClosedFormAssociation.surjective_identification
  μ p hp hn hmass hsym r C hu s j hDir.injective hAssoc
local notation "inc" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "same" => SourceClosedFormAssociation.identification_ambient μ p hp hn hmass hsym r C hu s j hAssoc
local notation "part[" z "," R "]" => OriginalWeakCaloricFamily.tests μ j (Metric.ball z R)
local notation "part_eq" => OriginalCaloricPartTests.tests_eq μ p hp hn hmass hsym r C hu s j hDir hReg hAssoc

include hDir hReg hp hn hmass hsym hu hAssoc in
/-- Local killed-form domination implies membership in the exact original
part-form closure and preserves the energy sign of the test. -/
theorem exists_test (z : X) (R : ℝ) (v k : V) (hk : k ∈ part[z,R])
    (hnk : ∀ᵐ x ∂μ, 0 ≤ j k x) (hle : ∀ᵐ x ∂μ, j v x ≤ j k x) :
    ∃ w : V, w ∈ part[z,R] ∧ j w = Lp.posPart (j v) ∧
      0 ≤ ClosedFormAssociation.energy j v w := by
  obtain ⟨w,hw,henergy⟩ := SourceFormPositivePart.exists_test μ p hp hn hmass hsym r C hu s
    j hDir hAssoc v
  have hboth : ∀ᵐ x ∂μ, 0 ≤ j w x ∧ j w x ≤ j k x := by
    rw [hw]
    filter_upwards [Lp.coeFn_posPart (j v),hnk,hle] with x hx h₀ h₁
    rw [hx]
    exact ⟨le_max_right _ _,max_le h₁ h₀⟩
  refine ⟨w,?_,hw,henergy⟩
  have hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (inc a : X → ℝ) =ᵐ[μ] f} := by
    apply (SourceLocalFormClipping.completed_regular μ p hp hn hmass hsym r C hu s j hDir hReg hAssoc).mono
    intro a ha
    obtain ⟨f,hrep,hf,_⟩ := ha
    exact ⟨f,hf,hrep⟩
  have hU (ψ : X → ℝ) (hψ : Continuous ψ) (hK : HasCompactSupport ψ) (ε : ℝ)
      (hε : 0 < ε) : ∃ (a : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (inc a : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε := by
    obtain ⟨b,f,hrep,hf,hK',h⟩ := hReg.uniform_dense ψ hψ hK ε hε
    obtain ⟨a,rfl⟩ := onto b
    rw [same] at hrep
    exact ⟨a,f,hf,hK',hrep,fun x ↦ (h x).le⟩
  obtain ⟨b,rfl⟩ := onto w
  obtain ⟨a,rfl⟩ := onto k
  rw [same,same] at hboth
  rw [part_eq] at hk ⊢
  let e := SourceFormCompactCore.closure_iff μ p hp hn hmass hsym r C hu s j hAssoc z R
  apply (e b).mpr
  exact OriginalFormPartIdeal.mem_of_dominated μ p hp hn hmass hsym r C hu s hD hU
    z R b a ((e a).mp hk) (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)

end BCCK.OriginalPartPositiveTest
