module

public import BCCK.SourceLocalFormClipping
public import Mathlib.MeasureTheory.Function.LpOrder

/-! # A nonnegative local caloric function has a globally nonnegative form lift -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.OriginalNonnegativeCaloricCurve
open LocalCaloricL2 SourceDirichletFormContract

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : Dirichlet μ j) (hReg : Regular μ j)
  (hLoc : StronglyLocal μ j)
  (hAssoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)
  (U : Set X) (hU : IsOpen U) (I : Set ℝ)
local notation "R" => restrictLE (Measure.restrict_le_self (μ := μ) (s := U))
local notation "E" => ClosedFormAssociation.energy j
local notation "tests" => OriginalWeakCaloricFamily.tests μ j U

include hp hn hmass hsym hu hDir hReg hLoc hAssoc hU in
/-- Taking the original form positive part preserves the exact local curve and
its weak equation, by genuine strong locality. -/
theorem lift (u : ℝ × X → ℝ) (hCal : OriginalWeakCaloricFamily.IsCaloric μ j I U u)
    (hpos : ∀ t ∈ I, ∀ᵐ x ∂μ.restrict U, 0 ≤ u (t,x)) :
    ∃ (v : ℝ → V) (a : ℝ → Lp ℝ 2 (μ.restrict U)),
      (∀ t, 0 ≤ j (v t)) ∧ (∀ t ∈ I, (j (v t) : X → ℝ) =ᵐ[μ.restrict U] fun x ↦ u (t,x)) ∧
      ∀ t ∈ I, (∀ g : Lp ℝ 2 (μ.restrict U),
        HasDerivWithinAt (fun q ↦ inner ℝ (R (j (v q))) g) (inner ℝ (a t) g) I t) ∧
      ∀ g ∈ tests, E (v t) g = -inner ℝ (a t) (R (j g)) := by
  classical
  obtain ⟨w,hw,he⟩ := hCal
  let v (t : ℝ) := (SourceFormPositivePart.exists_test μ p hp hn hmass hsym r C hu s
    j hDir hAssoc (w t)).choose
  have hv (t : ℝ) : j (v t) = Lp.posPart (j (w t)) :=
    (SourceFormPositivePart.exists_test μ p hp hn hmass hsym r C hu s j hDir hAssoc (w t)).choose_spec.1
  have hval (t : ℝ) : (j (v t) : X → ℝ) =ᵐ[μ] fun x ↦ max (j (w t) x) 0 := by
    rw [hv]
    exact Lp.coeFn_posPart _
  have hlocal (t : ℝ) (ht : t ∈ I) :
      (j (v t) : X → ℝ) =ᵐ[μ.restrict U] fun x ↦ u (t,x) := by
    filter_upwards [(hval t).filter_mono (ae_mono Measure.restrict_le_self),hw t ht,hpos t ht]
      with x hx hw hp
    rw [hx,hw,max_eq_left hp]
  have hL (t : ℝ) (ht : t ∈ I) : R (j (v t)) = R (j (w t)) := by
    apply Lp.ext
    exact (restrictLE_ae Measure.restrict_le_self _).trans
      ((hlocal t ht).trans (hw t ht).symm |>.trans (restrictLE_ae Measure.restrict_le_self _).symm)
  let a (t : ℝ) : Lp ℝ 2 (μ.restrict U) := if ht : t ∈ I then (he t ht).choose else 0
  refine ⟨v,a,?_,hlocal,?_⟩
  · intro t
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [hval t] with x hx
    rw [hx,Pi.zero_apply]
    exact le_max_right _ _
  · intro t ht
    have ha : a t = (he t ht).choose := by dsimp only [a]; rw [dite_eq_left ht]
    rw [ha]
    obtain ⟨hd,hg⟩ := (he t ht).choose_spec
    refine ⟨fun g ↦ (hd g).congr_of_mem (fun q hq ↦ by rw [hL q hq]) ht,?_⟩
    intro g hgt
    have hDiff : (j (v t - w t) : X → ℝ) =ᵐ[μ] fun x ↦ max (j (w t) x) 0 - j (w t) x := by
      rw [map_sub]
      filter_upwards [hval t,Lp.coeFn_sub (j (v t)) (j (w t))] with x hq hx
      rw [hx,Pi.sub_apply,hq]
    have hZero : ∀ᵐ x ∂μ, x ∈ U → j (v t-w t) x = 0 :=
      (ae_restrict_iff' hU.measurableSet).mp (by
        filter_upwards [hDiff.filter_mono (ae_mono Measure.restrict_le_self),hw t ht,hpos t ht]
          with x hx hy hz
        rw [hx,hy,max_eq_left hz,sub_self])
    have hnDiff : ∀ᵐ x ∂μ, 0 ≤ j (v t-w t) x := by
      filter_upwards [hDiff] with x hx
      rw [hx]
      exact sub_nonneg.mpr (le_max_left _ _)
    have hE := SourceLocalFormClipping.energy_zero_of_nonneg μ p hp hn hmass hsym r C hu s
      j hDir hReg hAssoc hLoc U hU (v t-w t) hnDiff hZero g hgt
    have hEg := hg g hgt
    unfold ClosedFormAssociation.energy at hE hEg ⊢
    simp only [map_sub,inner_sub_left] at hE
    linarith

end BCCK.OriginalNonnegativeCaloricCurve
