module

public import BCCK.SourceFormPositivePart
public import BCCK.OriginalFormCompactDominated
public import BCCK.OriginalCaloricPartTests

/-! # Localizing a signed form curve by its actual positive part -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.SourceLocalFormClipping

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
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

include hDir hReg hAssoc in
/-- The isometric identification transfers the original form's compact
continuous density without changing representatives or topology. -/
theorem completed_regular :
    Dense {a : F | ∃ f : X → ℝ, (inc a : X → ℝ) =ᵐ[μ] f ∧
      Continuous f ∧ HasCompactSupport f} := by
  apply Metric.dense_iff.mpr
  intro a ε hε
  obtain ⟨w,hw,hd⟩ := hReg.form_dense.exists_dist_lt (L a) hε
  obtain ⟨v,hv⟩ := onto w
  refine ⟨v,?_,?_⟩
  · change dist v a < ε
    rw [← (L).dist_map,hv,dist_comm]
    exact hd
  · have he : j w = inc v := by rw [← hv,same]
    obtain ⟨f,hrep,hcf,hK⟩ := hw
    rw [he] at hrep
    exact ⟨f,hrep,hcf,hK⟩

omit [SecondCountableTopology X] [SFinite μ] in
private theorem support_subset_of_ae_zero (f : Lp ℝ 2 μ) (K : Set X) (hK : IsClosed K)
    (hf : ∀ᵐ x ∂μ, x ∉ K → f x = 0) :
    SourceDirichletFormContract.support μ f ⊆ K := by
  apply Measure.support_subset_of_isClosed hK
  rw [mem_ae_iff]
  let d := fun x ↦ ENNReal.ofReal ‖f x‖
  change μ.withDensity d Kᶜ = 0
  have hd : Measurable d := (Lp.stronglyMeasurable f).measurable.norm.ennreal_ofReal
  rw [withDensity_apply d hK.isOpen_compl.measurableSet,
    lintegral_eq_zero_iff' hd.aemeasurable]
  apply (ae_restrict_iff' hK.isOpen_compl.measurableSet).mpr
  filter_upwards [hf] with x hx hxK
  simp only [d,hx hxK,norm_zero,ENNReal.ofReal_zero,Pi.zero_apply]

include hp hn hmass hsym hu hAssoc hDir hReg in
/-- Strong locality extends to a nonnegative original form vector
vanishing near the test, even if the first vector has unbounded support. -/
theorem energy_zero_of_nonneg (hLoc : SourceDirichletFormContract.StronglyLocal μ j)
    (U : Set X) (hU : IsOpen U) (v : V) (hpos : ∀ᵐ x ∂μ, 0 ≤ j v x)
    (hz : ∀ᵐ x ∂μ, x ∈ U → j v x = 0) (w : V)
    (hw : w ∈ OriginalWeakCaloricFamily.tests μ j U) :
    ClosedFormAssociation.energy j v w = 0 := by
  obtain ⟨b,rfl⟩ := onto v
  rw [same] at hpos hz
  obtain ⟨a,ha,hA⟩ := OriginalFormCompactDominated.exists_sequence μ p hp hn hmass hsym r C hu s
    (completed_regular μ p hp hn hmass hsym r C hu s j hDir hReg hAssoc) b hpos
  have hTest (g : V) (hK : IsCompact (SourceDirichletFormContract.support μ (j g)))
      (hKU : SourceDirichletFormContract.support μ (j g) ⊆ U) :
      ClosedFormAssociation.energy j (L b) g = 0 := by
    have hterm (n : ℕ) : ClosedFormAssociation.energy j (L (a n)) g = 0 := by
      obtain ⟨hord,K,hK',hzK⟩ := hA n
      have hcompact : IsCompact (SourceDirichletFormContract.support μ (j (L (a n)))) := by
        apply hK'.of_isClosed_subset Measure.isClosed_support
        rw [same]
        exact support_subset_of_ae_zero μ (inc (a n)) K hK'.isClosed hzK
      apply hLoc (L (a n)) g hcompact hK U hU hKU 0
      rw [same]
      filter_upwards [hord,hz] with x hx hzx hxU
      exact le_antisymm (hx.2.trans_eq (hzx hxU)) hx.1
    have hC : Continuous (fun v ↦ ClosedFormAssociation.energy j (L v) g) := by
      unfold ClosedFormAssociation.energy
      fun_prop
    exact tendsto_nhds_unique (hC.continuousAt.tendsto.comp ha)
      (by simpa only [Function.comp_def,hterm] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0)))
  let Z : Set V := {g | ClosedFormAssociation.energy j (L b) g = 0}
  change w ∈ Z
  apply closure_minimal _ _ hw
  · exact fun g hg ↦ hTest g hg.1 hg.2
  · apply isClosed_eq _ continuous_const
    unfold ClosedFormAssociation.energy
    fun_prop

end BCCK.SourceLocalFormClipping
