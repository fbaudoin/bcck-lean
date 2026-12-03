module

public import BCCK.OriginalWeakCaloricFamily
public import BCCK.SourceFormCompactLocalization

/-! # The source caloric test space is the literal ball part domain -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.OriginalCaloricPartTests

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

local notation "core[" z "," R "]" => SourceFormCompactCore.core μ p hp hn hmass hsym r C hu s j hAssoc z R

include hDir hReg in
/-- A compact support of a spatial form class is enough for membership
in the actual ball part, whose core uses continuous compact representatives. -/
theorem tests_eq (z : X) (R : ℝ) :
    OriginalWeakCaloricFamily.tests μ j (Metric.ball z R) =
      ((core[z,R]).topologicalClosure : Set V) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
    intro v hv
    refine SourceFormCompactLocalization.mem_closure μ p hp hn hmass hsym r C hu s j hDir.injective
      hAssoc z R _ hv.1 hv.2 ?_ ?_ v ?_
    · apply hReg.form_dense.mono
      intro a ha
      obtain ⟨f,hrep,hc,_⟩ := ha
      exact ⟨f,hc,hrep⟩
    · intro ψ hψ hC ε hε
      obtain ⟨u,f,hrep,hf,hfC,h⟩ := hReg.uniform_dense ψ hψ hC ε hε
      exact ⟨u,f,hf,hfC,hrep,fun x ↦ (h x).le⟩
    · exact SourceDirichletFormContract.ae_zero_off_support μ (j v)
  · change closure (core[z,R] : Set V) ⊆ closure _
    apply closure_mono
    intro v hv
    obtain ⟨K,hK,hKB,f,hf,hLp,hzero,hrep⟩ :=
      (SourceFormCompactCore.mem_core_iff μ p hp hn hmass hsym r C hu s
        j hDir.injective hAssoc z R v).mp hv
    have he : (j v : X → ℝ) =ᵐ[μ] f := hrep ▸ hLp.coeFn_toLp
    change IsCompact (SourceDirichletFormContract.support μ (j v)) ∧
      SourceDirichletFormContract.support μ (j v) ⊆ Metric.ball z R
    rw [SourceDirichletFormContract.support_eq_tsupport μ (j v) f hf he]
    have hsub : tsupport f ⊆ K := closure_minimal (fun x hx ↦ by
      by_contra hxK
      exact hx (hzero x hxK)) hK.isClosed
    exact ⟨hK.of_isClosed_subset isClosed_closure hsub,hsub.trans hKB⟩

end BCCK.OriginalCaloricPartTests
