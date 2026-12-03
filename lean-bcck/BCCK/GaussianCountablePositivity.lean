module
public import BCCK.GaussianSequencePositivity
/-! # Actual Gaussian positivity for every countable coordinate product

A genuine coordinate injection into ℕ gives a measure-preserving restriction,
not a sample-space isomorphism. Literal copied mixing commutes with this
restriction. Thus the proved sequence positivity theorem transfers to every
countable product, including finite and empty coordinate types.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianCountablePositivity
variable {ι : Type*} (j : ι → ℕ) (hj : Function.Injective j)

/-- Literal restriction of the original sequence along an injective coordinate map. -/
def restrict (x : ℕ → ℝ) : ι → ℝ := fun i ↦ x (j i)

include hj in
/-- The actual product marginal law is derived from injectivity. -/
theorem measurePreserving_restrict : MeasurePreserving (restrict j)
    (GaussianProductMix.law ℕ) (GaussianProductMix.law ι) :=
  ⟨by unfold restrict; fun_prop,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ gaussianReal 0 1) hj⟩

/-- The genuine isometric marginal pullback into sequence L². -/
def pullback : Lp ℝ 2 (GaussianProductMix.law ι) →ₗᵢ[ℝ]
    Lp ℝ 2 (GaussianProductMix.law ℕ) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_restrict j hj)

/-- Chosen classes retain their literal marginal pullback AE. -/
theorem pullback_ae (f : Lp ℝ 2 (GaussianProductMix.law ι)) :
    pullback j hj f =ᵐ[GaussianProductMix.law ℕ] (fun x ↦ f (restrict j x)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_restrict j hj)

/-- Actual copied-average operators commute with the genuine marginal pullback. -/
theorem operator_pullback (a : ℝ) (ha : |a| ≤ 1)
    (f : Lp ℝ 2 (GaussianProductMix.law ι)) :
    GaussianProductMix.operator ℕ a ha (pullback j hj f) =
      pullback j hj (GaussianProductMix.operator ι a ha f) := by
  have hrep := pullback_ae j hj f
  have hprod := (GaussianProductMix.measurePreserving_mix ℕ a ha).quasiMeasurePreserving.ae hrep
  have hp := pullback_ae j hj (GaussianProductMix.operator ι a ha f)
  have hQ := (measurePreserving_restrict j hj).quasiMeasurePreserving.ae
    (GaussianProductMix.operator_ae_eq ι a ha f)
  apply Lp.ext
  filter_upwards [GaussianProductMix.operator_ae_eq ℕ a ha (pullback j hj f),
    Measure.ae_ae_of_ae_prod hprod,hp,hQ] with x hx hprod hp hQ
  rw [hx,hp,hQ,integral_congr_ae hprod]
  have hm : StronglyMeasurable (fun z : ι → ℝ ↦
      f (GaussianProductMix.mix a (restrict j x,z))) :=
    (Lp.stronglyMeasurable f).comp_measurable (by unfold GaussianProductMix.mix; fun_prop)
  have hi := integral_map (μ := GaussianProductMix.law ℕ)
    (measurePreserving_restrict j hj).measurable.aemeasurable hm.aestronglyMeasurable
  rw [(measurePreserving_restrict j hj).map_eq] at hi
  exact hi.symm

include j hj in
/-- Actual sequence positivity transfers along a proved injective marginal law. -/
theorem operator_pos_of_injective (a : ℝ) (ha : |a| < 1)
    (f : Lp ℝ 2 (GaussianProductMix.law ι))
    (hn : 0 ≤ᵐ[GaussianProductMix.law ι] f) (hz : f ≠ 0) :
    ∀ᵐ x ∂GaussianProductMix.law ι, 0 < GaussianProductMix.operator ι a ha.le f x := by
  have hnonneg : 0 ≤ᵐ[GaussianProductMix.law ℕ] (pullback j hj f) := by
    filter_upwards [pullback_ae j hj f,
      (measurePreserving_restrict j hj).quasiMeasurePreserving.ae hn] with x he hn
    rw [he]
    exact hn
  have hne : pullback j hj f ≠ 0 := by
    intro he
    exact hz ((pullback j hj).injective (he.trans (map_zero (pullback j hj)).symm))
  have hpos := GaussianSequencePositivity.operator_pos a ha (pullback j hj f) hnonneg hne
  rw [operator_pullback] at hpos
  have hp : ∀ᵐ x ∂GaussianProductMix.law ℕ,
      0 < GaussianProductMix.operator ι a ha.le f (restrict j x) := by
    filter_upwards [hpos,pullback_ae j hj
      (GaussianProductMix.operator ι a ha.le f)] with x hx he
    rwa [he] at hx
  have h := ae_map_iff (μ := GaussianProductMix.law ℕ)
    (measurePreserving_restrict j hj).measurable.aemeasurable
    (measurableSet_lt (measurable_const (a := (0 : ℝ)))
      (Lp.stronglyMeasurable (GaussianProductMix.operator ι a ha.le f)).measurable)
  rw [(measurePreserving_restrict j hj).map_eq] at h
  exact h.mpr hp

omit j hj in
/-- Positivity improvement includes EVERY countable index, finite and empty included. -/
theorem operator_pos [Countable ι] (a : ℝ) (ha : |a| < 1)
    (f : Lp ℝ 2 (GaussianProductMix.law ι))
    (hn : 0 ≤ᵐ[GaussianProductMix.law ι] f) (hz : f ≠ 0) :
    ∀ᵐ x ∂GaussianProductMix.law ι, 0 < GaussianProductMix.operator ι a ha.le f x := by
  let := Encodable.ofCountable ι
  exact operator_pos_of_injective Encodable.encode Encodable.encode_injective a ha f hn hz
end BCCK.GaussianCountablePositivity
