module
public import BCCK.ClosedFormAssociation
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The standing Dirichlet form clauses on the original spatial L²

The form space uses the shifted inner product. The unshifted form is
therefore the shifted pairing minus the original L² pairing. Compact
support in locality refers to the support of the density measure of the
actual L² class. The two distinct densities in regularity are spelled out.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section

namespace BCCK.SourceDirichletFormContract

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X)

/-- Essential support of a real spatial L² class, using its original measure. -/
def support (u : Lp ℝ 2 μ) : Set X :=
  (μ.withDensity (fun x ↦ ENNReal.ofReal ‖u x‖)).support

/-- The original L² class vanishes almost everywhere outside its essential support. -/
theorem ae_zero_off_support [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]
    (u : Lp ℝ 2 μ) : ∀ᵐ x ∂μ, x ∉ support μ u → u x = 0 := by
  let f := fun x : X ↦ ENNReal.ofReal ‖u x‖
  let K := support μ u
  have hfm : Measurable f := (Lp.stronglyMeasurable u).measurable.norm.ennreal_ofReal
  have hKm : MeasurableSet Kᶜ := Measure.isOpen_compl_support.measurableSet
  have hz : μ.withDensity f Kᶜ = 0 := Measure.measure_compl_support
  rw [withDensity_apply f hKm] at hz
  have h := (lintegral_eq_zero_iff' hfm.aemeasurable).mp hz
  apply (ae_restrict_iff' hKm).mp
  filter_upwards [h] with x hx
  change ENNReal.ofReal ‖u x‖ = 0 at hx
  exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (norm_nonneg _))

/-- A continuous representative under a full-support original measure has the
same topological support as its spatial L² class. -/
theorem support_eq_tsupport [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]
    [μ.IsOpenPosMeasure] (u : Lp ℝ 2 μ) (f : X → ℝ) (hf : Continuous f)
    (he : (u : X → ℝ) =ᵐ[μ] f) : support μ u = tsupport f := by
  let g := fun x : X ↦ ENNReal.ofReal ‖u x‖
  have hm : Measurable g := (Lp.stronglyMeasurable u).measurable.norm.ennreal_ofReal
  have hs : MeasurableSet (tsupport f)ᶜ := isClosed_closure.measurableSet.compl
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed (t := tsupport f) isClosed_closure
    rw [mem_ae_iff]
    change μ.withDensity g (tsupport f)ᶜ = 0
    rw [withDensity_apply g hs,lintegral_eq_zero_iff' hm.aemeasurable]
    apply (ae_restrict_iff' hs).mpr
    filter_upwards [he] with x hx hxf
    change g x = 0
    simp only [g,hx,image_eq_zero_of_notMem_tsupport hxf,norm_zero,ENNReal.ofReal_zero]
  · apply closure_minimal _ Measure.isClosed_support
    have hU : IsOpen (support μ u)ᶜ := Measure.isOpen_compl_support
    have hzero : f =ᵐ[μ.restrict (support μ u)ᶜ] (fun _ ↦ 0) := by
      apply (ae_restrict_iff' hU.measurableSet).mpr
      filter_upwards [he,ae_zero_off_support μ u] with x hxu hxzero hx
      exact hxu.symm.trans (hxzero hx)
    have hEq := Measure.eqOn_open_of_ae_eq hzero hU hf.continuousOn continuousOn_const
    intro x hx
    by_contra hn
    exact hx (hEq hn)

/-- The pointwise unit truncation interpreted in the original spatial L² class. -/
def Markovian (j : V →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ u : V, ∃ v : V,
    (j v : X → ℝ) =ᵐ[μ] (fun x ↦ max 0 (min (j u x) 1)) ∧
      ClosedFormAssociation.energy j v v ≤ ClosedFormAssociation.energy j u u

/-- Exact closed-form data in the complete shifted norm on V. -/
structure Dirichlet [CompleteSpace V] (j : V →L[ℝ] Lp ℝ 2 μ) : Prop where
  injective : Function.Injective j
  dense : DenseRange j
  nonnegative : ∀ u : V, 0 ≤ ClosedFormAssociation.energy j u u
  markov : Markovian μ j

/-- The same continuous compactly supported form representatives are dense in the
shifted form norm and uniformly dense among the compactly supported continuous functions. -/
structure Regular (j : V →L[ℝ] Lp ℝ 2 μ) : Prop where
  form_dense : Dense {u : V | ∃ f : X → ℝ,
    (j u : X → ℝ) =ᵐ[μ] f ∧ Continuous f ∧ HasCompactSupport f}
  uniform_dense : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → ∀ ε > 0,
    ∃ (u : V) (g : X → ℝ), (j u : X → ℝ) =ᵐ[μ] g ∧ Continuous g ∧ HasCompactSupport g ∧
      ∀ x, |g x-f x| < ε

/-- The original form is strongly local on two compactly supported domain
members when one is constant on an open neighborhood of the other's support. -/
def StronglyLocal (j : V →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ u v : V, IsCompact (support μ (j u)) → IsCompact (support μ (j v)) →
    ∀ U : Set X, IsOpen U → support μ (j v) ⊆ U → ∀ c : ℝ,
      (∀ᵐ x ∂μ, x ∈ U → j u x = c) → ClosedFormAssociation.energy j u v = 0

omit [TopologicalSpace X] in
/-- The original energy is symmetric bilinear because it subtracts the two
actual Hilbert pairings. -/
theorem energy_symm (j : V →L[ℝ] Lp ℝ 2 μ) (u v : V) :
    ClosedFormAssociation.energy j u v = ClosedFormAssociation.energy j v u := by
  simp only [ClosedFormAssociation.energy,real_inner_comm]

omit [TopologicalSpace X] in
theorem energy_add_left (j : V →L[ℝ] Lp ℝ 2 μ) (u v w : V) :
    ClosedFormAssociation.energy j (u+v) w =
      ClosedFormAssociation.energy j u w + ClosedFormAssociation.energy j v w := by
  simp only [ClosedFormAssociation.energy,map_add,inner_add_left]
  ring

omit [TopologicalSpace X] in
theorem energy_smul_left (j : V →L[ℝ] Lp ℝ 2 μ) (a : ℝ) (u v : V) :
    ClosedFormAssociation.energy j (a • u) v = a * ClosedFormAssociation.energy j u v := by
  simp only [ClosedFormAssociation.energy,map_smul,real_inner_smul_left]
  ring

omit [TopologicalSpace X] in
/-- The shifted energy and the squared original form norm agree exactly. -/
theorem shifted_norm (j : V →L[ℝ] Lp ℝ 2 μ) (u : V) :
    ‖u‖^2 = ‖j u‖^2 + ClosedFormAssociation.energy j u u := by
  simp only [ClosedFormAssociation.energy,real_inner_self_eq_norm_sq]
  ring

end BCCK.SourceDirichletFormContract
