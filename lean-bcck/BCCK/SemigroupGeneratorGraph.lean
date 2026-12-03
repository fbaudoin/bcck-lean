module

public import BCCK.SemigroupResolventEvolution
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Entire literal right-generator graph from the actual semigroup resolvent

The existential right-derivative domain is defined before any characterization.
Bounded-resolvent composition and the proved FTC derivative on its range give
rightDerivative(f,a) iff R(f−a)=f, hence the full domain equals ACTUAL ranR.
A one-sided contraction maximum gives the nonpositive quadratic form. No domain,
generator boundedness or selfadjointness conclusion is supplied as a premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace BCCK.SemigroupGeneratorGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon

def HasRightDerivative (f a : H) : Prop := HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0

omit [CompleteSpace H] in
theorem rightDerivative_unique {f a b : H}
    (ha : HasRightDerivative T f a) (hb : HasRightDerivative T f b) : a = b :=
  (ha.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    (hb.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))

def rightDomain : Submodule ℝ H where
  carrier := {f | ∃ a, HasRightDerivative T f a}
  zero_mem' := ⟨0, by simpa only [HasRightDerivative,map_zero] using
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : H))⟩
  add_mem' := by
    intro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    apply (ha.add hb).congr_of_mem
    · intro t _
      exact map_add (P t) f g
    · exact (le_rfl : (0 : ℝ) ≤ 0)
  smul_mem' := by
    intro c f ⟨a,ha⟩
    refine ⟨c • a,?_⟩
    apply (ha.const_smul c).congr_of_mem
    · intro t _
      exact map_smul (P t) c f
    · exact (le_rfl : (0 : ℝ) ≤ 0)

include hc hcon hadd hzero in
theorem resolvent_derivative {f a : H} (ha : HasRightDerivative T f a) : R a = R f - f := by
  have hd := (R).hasFDerivAt.comp_hasDerivWithinAt 0 ha
  have he : HasDerivWithinAt (fun t : ℝ ↦ P t (R f)) (R a) (Ici 0) 0 := by
    apply hd.congr_of_mem
    · intro t ht
      exact SemigroupResolventEvolution.evolution_resolvent_comm T hc hcon hadd t ht f
    · exact (le_rfl : (0 : ℝ) ≤ 0)
  exact rightDerivative_unique T he
    (SemigroupResolventEvolution.hasDerivWithinAt_zero T hc hcon hadd hzero f)

include hc hcon hadd hzero in
/-- The entire literal right-derivative graph equals the actual bounded-resolvent equation. -/
theorem rightDerivative_iff_resolvent (f a : H) : HasRightDerivative T f a ↔ R (f-a) = f := by
  constructor
  · intro ha
    rw [map_sub,resolvent_derivative T hc hcon hadd hzero ha,sub_sub_cancel]
  · intro he
    have hd := SemigroupResolventEvolution.hasDerivWithinAt_zero T hc hcon hadd hzero (f-a)
    rw [he,sub_sub_cancel] at hd
    exact hd

include hc hcon hadd hzero in
theorem rightDomain_eq_range : rightDomain T = (R).range := by
  ext f
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨f-a,(rightDerivative_iff_resolvent T hc hcon hadd hzero f a).mp ha⟩
  · rintro ⟨g,rfl⟩
    exact ⟨R g-g,SemigroupResolventEvolution.hasDerivWithinAt_zero T hc hcon hadd hzero g⟩

include hcon hzero in
omit [CompleteSpace H] in
/-- Actual contractions force the literal right-generator quadratic form to be nonpositive. -/
theorem inner_nonpos_of_rightDerivative {f a : H} (ha : HasRightDerivative T f a) :
    inner ℝ f a ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ inner ℝ f (P t f)
  have hz : P 0 = ContinuousLinearMap.id ℝ H := by
    simpa only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_zero] using hzero
  have hg : HasDerivWithinAt g (inner ℝ f a) (Ici 0) 0 :=
    (innerSL ℝ f).hasFDerivAt.comp_hasDerivWithinAt 0 ha
  have hm : IsMaxOn g (Ici 0) 0 := by
    intro t _
    change inner ℝ f (P t f) ≤ inner ℝ f (P 0 f)
    rw [hz, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    calc
      _ ≤ ‖f‖ * ‖P t f‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_left (hcon t.toNNReal f) (norm_nonneg _)
      _ = _ := (pow_two _).symm
  have hy : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    have hseg : openSegment ℝ (0 : ℝ) 1 ⊆ Ici 0 := by
      intro t ht
      exact (openSegment_subset_Ioo (zero_lt_one : (0 : ℝ) < 1) ht).1.le
    simpa only [sub_zero] using sub_mem_posTangentConeAt_of_openSegment_subset hseg
  simpa using hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hg.hasFDerivWithinAt hy

end BCCK.SemigroupGeneratorGraph
