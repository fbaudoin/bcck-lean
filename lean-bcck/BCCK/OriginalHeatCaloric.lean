module

public import BCCK.OriginalWeakCaloricFamily
public import BCCK.SourceHeatGeneratorIdentification
public import BCCK.HeatOperatorDerivative
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The original heat semigroup solves the weak caloric equation -/

@[expose] public section
open MeasureTheory Set
open scoped Topology ENNReal NNReal InnerProductSpace
noncomputable section

namespace BCCK.OriginalHeatCaloric
open LocalCaloricL2

variable {X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [HereditarilyLindelofSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X) [SFinite μ] (j : V →L[ℝ] Lp ℝ 2 μ)
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p) (r C : ℝ)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

local notation "extend" => SourceSemigroupKernelSymmetry.extend s.operator

include k hu in
omit [MetricSpace X] [BorelSpace X] [HereditarilyLindelofSpace X] in
private theorem derivative_orbit (f : Lp ℝ 2 μ) (t : ℝ) (ht : 0 < t) :
    ∃ a, HasDerivAt (fun q : ℝ ↦ extend q f) a t ∧
      (extend t f, a) ∈ s.generator.graph := by
  have hcont := SourceHeatGeneratorIdentification.orbitContinuous μ p k.measurable
    k.nonneg k.mass k.symmetric r C hu s
  have hder := HeatOperatorDerivative.hasDerivAt_real_evolution_apply μ p k.measurable
    k.nonneg k.mass k.symmetric r C hu hcont k.chapman t ht f
  have horbit : (fun q : ℝ ↦ HeatL2Decay.evolution μ p k.measurable
      k.nonneg k.mass k.symmetric r C hu q f) = fun q : ℝ ↦ extend q f := by
    funext q
    rw [SourceHeatGeneratorIdentification.evolution_eq_extend μ p k.measurable
      k.nonneg k.mass k.symmetric r C hu s]
  rw [horbit] at hder
  refine ⟨_,hder,(s.graph _ _).mp ?_⟩
  have hd := hder.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).add_const t) (by simp)
  simp only [one_smul] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
  intro q hq
  have hcomp := congrFun (congrArg DFunLike.coe (s.comp q.toNNReal t.toNNReal)) f
  simpa only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_add hq ht.le,
    Function.comp_apply, id_eq, ContinuousLinearMap.comp_apply] using hcomp

include k hu in
/-- On every positive time window and open spatial region the genuine kernel
action on the initial vector is caloric for the original associated form. -/
theorem source_isCaloric
    (hAssoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
      ClosedFormAssociation.WeakGraph j f a)
    (f : Lp ℝ 2 μ) (I : Set ℝ) (U : Set X) (hI : I ⊆ Ioi 0) :
    OriginalWeakCaloricFamily.IsCaloric μ j I U
      (fun q ↦ ∫ y, p q.1 q.2 y * f y ∂μ) := by
  have hex (t : ℝ) (ht : 0 < t) : ∃ (v : V) (a : Lp ℝ 2 μ),
      j v = extend t f ∧ HasDerivAt (fun q : ℝ ↦ extend q f) a t ∧
      ∀ g : V, ClosedFormAssociation.energy j v g = -inner ℝ a (j g) := by
    obtain ⟨a,hd,hg⟩ := derivative_orbit μ p k s r C hu f t ht
    obtain ⟨v,hv,he⟩ := (hAssoc _ _).mp hg
    exact ⟨v,a,hv,hd,he⟩
  let v (t : ℝ) : V := if ht : 0 < t then (hex t ht).choose else 0
  have hv (t : ℝ) (ht : 0 < t) : j (v t) = extend t f := by
    simpa only [v,dite_eq_left ht] using (hex t ht).choose_spec.choose_spec.1
  refine ⟨v,?_,?_⟩
  · intro t ht
    rw [hv t (hI ht)]
    apply Filter.EventuallyEq.filter_mono _ (ae_mono Measure.restrict_le_self)
    have hk := s.kernel t.toNNReal (Real.toNNReal_pos.mpr (hI ht)) f
    simpa only [SourceSemigroupKernelSymmetry.extend,Real.coe_toNNReal t (hI ht).le] using hk
  · intro t ht
    have h := (hex t (hI ht)).choose_spec.choose_spec
    let a := (hex t (hI ht)).choose_spec.choose
    let hμ : μ.restrict U ≤ μ := Measure.restrict_le_self
    refine ⟨restrictLE hμ a,?_,?_⟩
    · intro g
      have hd (g₀ : Lp ℝ 2 μ) :=
        h.2.1.hasDerivWithinAt.inner ℝ (hasDerivWithinAt_const (x := t) (s := I) g₀)
      have hd' (g₀ : Lp ℝ 2 μ) : HasDerivWithinAt (fun q ↦ inner ℝ (extend q f) g₀)
          (inner ℝ a g₀) I t := by
        simpa only [inner_zero_right,zero_add] using hd g₀
      apply (weakDerivative_restrict hμ _ a I t hd' g).congr_of_mem _ ht
      intro q hq
      rw [hv q (hI hq)]
    · intro g hg
      rw [OriginalWeakCaloricFamily.inner_local_global_tests μ j a hg]
      have he : ClosedFormAssociation.energy j (v t) g = -inner ℝ a (j g) := by
        have htpos : 0 < t := hI ht
        dsimp only [v]
        rw [dite_eq_left htpos]
        exact h.2.2 g
      rw [he,add_neg_cancel]

end BCCK.OriginalHeatCaloric
