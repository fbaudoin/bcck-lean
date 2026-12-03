module
public import BCCK.DiscountedFormEnergy

/-! # The original given form controls its actual discounted heat step -/

@[expose] public section
open MeasureTheory UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceDiscountedFormEnergy

variable {X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (j : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective j)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)

include hp hn hmass hsym hu hj hassoc in
/-- The actual source original form test bounds the discounted step on the same L² vector. -/
theorem one_step_le (h : ℝ≥0) (hh : 0 < h) (u : V) :
    inner ℝ (j u) (j u - Real.exp (-(h : ℝ)) • s.operator h (j u)) ≤ (h : ℝ) * ‖u‖^2 := by
  let I := SourceClosedFormAssociation.identification μ p hp hn hmass hsym r C hu s j hassoc
  obtain ⟨v,hv⟩ := SourceClosedFormAssociation.surjective_identification
    μ p hp hn hmass hsym r C hu s j hj hassoc u
  have hamb : j u = OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s v := by
    rw [← hv]
    exact SourceClosedFormAssociation.identification_ambient μ p hp hn hmass hsym r C hu s j hassoc v
  have hnorm : ‖u‖ = ‖v‖ := by
    rw [← hv]
    exact I.norm_map v
  rw [hamb,hnorm]
  exact DiscountedFormEnergy.one_step_le s.operator s.continuous
    (OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s)
    (OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s)
    s.comp s.zero h hh v

end BCCK.SourceDiscountedFormEnergy
