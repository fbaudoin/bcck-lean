module

public import BCCK.OriginalWeakCaloricFamily
public import BCCK.PositiveSemigroupCore

/-! # Positive-time derivatives of the actual killed orbit in the original form domain -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalPartCaloricOrbit
open LocalCaloricL2

variable {X V S : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  (μ : Measure X) (j : V →L[ℝ] Lp ℝ 2 μ)
  (T : ℝ≥0 → S →L[ℝ] S) (J : S →L[ℝ] Lp ℝ 2 μ)
  (hc : ∀ f : S, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (U : Set X)

local notation "R" => restrictLE (Measure.restrict_le_self (μ := μ) (s := U))
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "test" => OriginalWeakCaloricFamily.tests μ j U

include hc hadd in
/-- Every positive-time orbit of an original generator-core vector has a
part-form valued representative and the actual weak caloric equation. -/
theorem core_curve
    (hGraph : ∀ f a : S, SemigroupGeneratorGraph.HasRightDerivative T f a →
      ∃ v ∈ test, j v = J f ∧ ∀ h ∈ test,
        ClosedFormAssociation.energy j v h = -inner ℝ (R (J a)) (R (j h)))
    (f a : S) (hder : SemigroupGeneratorGraph.HasRightDerivative T f a)
    (I : Set ℝ) (hs : ℝ) (hI : I ⊆ Ioi hs) :
    ∃ v : ℝ → V,
      (∀ t ∈ I, v t ∈ test ∧ j (v t) = J (P (t-hs) f)) ∧
      ∀ t ∈ I,
        (∀ g : Lp ℝ 2 (μ.restrict U),
          HasDerivWithinAt (fun q ↦ inner ℝ (R (j (v q))) g)
            (inner ℝ (R (J (P (t-hs) a))) g) I t) ∧
        ∀ h ∈ test, ClosedFormAssociation.energy j (v t) h =
          -inner ℝ (R (J (P (t-hs) a))) (R (j h)) := by
  have hex (t : ℝ) (ht : hs < t) := hGraph _ _
    (PositiveSemigroupCore.derivative_and_graph T hc hadd f a hder (t-hs) (sub_pos.mpr ht)).2
  let v (t : ℝ) : V := if ht : hs < t then (hex t ht).choose else 0
  have hv (t : ℝ) (ht : hs < t) : v t = (hex t ht).choose := by
    dsimp only [v]
    rw [dite_eq_left ht]
  refine ⟨v,?_,?_⟩
  · intro t ht
    rw [hv t (hI ht)]
    exact ⟨(hex t (hI ht)).choose_spec.1,(hex t (hI ht)).choose_spec.2.1⟩
  · intro t ht
    have hd := (PositiveSemigroupCore.derivative_and_graph T hc hadd f a hder (t-hs)
      (sub_pos.mpr (hI ht))).1.scomp t ((hasDerivAt_id t).sub_const hs)
    simp only [one_smul] at hd
    let A : S →L[ℝ] Lp ℝ 2 (μ.restrict U) := (R).comp J
    have hdl := A.hasFDerivAt.comp_hasDerivWithinAt t (hd.hasDerivWithinAt (s := I))
    refine ⟨?_,?_⟩
    · intro g
      have hp := hdl.inner ℝ (hasDerivWithinAt_const (x := t) (s := I) g)
      simp only [inner_zero_right,zero_add] at hp
      apply hp.congr_of_mem _ ht
      intro q hq
      rw [hv q (hI hq),(hex q (hI hq)).choose_spec.2.1]
      rfl
    · rw [hv t (hI ht)]
      exact (hex t (hI ht)).choose_spec.2.2

end BCCK.OriginalPartCaloricOrbit
