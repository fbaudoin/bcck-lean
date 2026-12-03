module
public import BCCK.SampleL2Sections
public import BCCK.HilbertIntegrandFubini
public import BCCK.ProductL2Tensor
/-! # Canonical sample sections from genuine time/sample class sections

The original sample-L² reordering is compatible with actual spatial-L² time
sections. Both scalar readers are canonical joint product representatives;
measurable-set Fubini compares them at each fixed time. No joint measurability
of arbitrary chosen nested representatives is asserted.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SampleL2TimeSections
variable {A Ω X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace X]
  (ν : Measure A) (P : Measure Ω) (μ : Measure X)
  [SigmaFinite ν] [SigmaFinite P] [SigmaFinite μ]

omit [SigmaFinite ν] in
/-- Canonical scalar sample/space reading recovers its genuine spatial class a.e. -/
theorem scalar_sections (c : Lp (Lp ℝ 2 μ) 2 P) :
    ∀ᵐ ω ∂P,
      (fun y ↦ HilbertIntegrandFubini.equivalence (H := ℝ) μ P c (y, ω)) =ᵐ[μ]
      (c ω : X → ℝ) := by
  let e := NestedL2Equivalence.equivalence P μ c
  have he : HilbertIntegrandFubini.equivalence (H := ℝ) μ P c =
      HilbertIntegrandFubini.swap (H := ℝ) μ P e := by
    change HilbertIntegrandFubini.swap (H := ℝ) μ P (PAM.L2Fubini.uncurry P μ c) =
      HilbertIntegrandFubini.swap (H := ℝ) μ P (NestedL2Embedding.embedding P μ c)
    exact congrArg (HilbertIntegrandFubini.swap (H := ℝ) μ P)
      (ProductL2Tensor.uncurry_eq_embedding P μ c)
  have hh := Filter.EventuallyEq.trans
    (Filter.Eventually.of_forall (fun q ↦ congrArg (fun f : Lp ℝ 2 (μ.prod P) ↦ f q) he))
    (HilbertIntegrandFubini.swap_ae (H := ℝ) μ P e)
  have hb := Measure.ae_ae_eq_curry_of_prod
    ((Measure.measurePreserving_swap (μ := P) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hh)
  have hs := NestedL2Sections.embedding_sections P μ c
  filter_upwards [hb, hs] with ω hb hs
  exact hb.trans hs

/-- Actual class-valued time sections determine canonical sample sections after reordering. -/
theorem of_time_sections (f : Lp (Lp ℝ 2 μ) 2 (ν.prod P))
    (c : A → Lp (Lp ℝ 2 μ) 2 P)
    (hc : ∀ᵐ t ∂ν, (c t : Ω → Lp ℝ 2 μ) =ᵐ[P] (fun ω ↦ f (t, ω))) :
    ∀ᵐ t ∂ν, ∀ᵐ y ∂μ,
      (SampleL2Sections.equivalence ν P μ f (t, y) : Ω → ℝ) =ᵐ[P]
        (fun ω ↦ HilbertIntegrandFubini.equivalence (H := ℝ) μ P (c t) (y, ω)) := by
  let F := NestedL2Equivalence.equivalence (ν.prod P) μ f
  have hf := Measure.ae_ae_of_ae_prod
    (NestedL2Sections.embedding_sections (ν.prod P) μ f)
  have hg := Measure.ae_ae_of_ae_prod (SampleL2Sections.sections ν P μ f)
  filter_upwards [hc, hf, hg] with t hc hf hg
  have hs := scalar_sections P μ (c t)
  have hw : ∀ᵐ ω ∂P, ∀ᵐ y ∂μ,
      F ((t, ω),y) = HilbertIntegrandFubini.equivalence (H := ℝ) μ P (c t) (y, ω) := by
    filter_upwards [hc, hf, hs] with ω hc hf hs
    filter_upwards [hf, hs] with y hf hs
    exact hf.trans ((congrArg (fun v : Lp ℝ 2 μ ↦ v y) hc.symm).trans hs.symm)
  have hm : MeasurableSet {q : Ω × X |
      F ((t, q.1), q.2) = HilbertIntegrandFubini.equivalence (H := ℝ) μ P (c t) (q.2, q.1)} :=
    measurableSet_eq_fun
      ((Lp.stronglyMeasurable F).measurable.comp (by fun_prop))
      ((Lp.stronglyMeasurable
        (HilbertIntegrandFubini.equivalence (H := ℝ) μ P (c t))).measurable.comp
        measurable_swap)
  have hp := (Measure.ae_prod_iff_ae_ae hm).mpr hw
  have hr := Measure.ae_ae_eq_curry_of_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := P)).quasiMeasurePreserving.ae_eq_comp hp)
  filter_upwards [hg, hr] with y hg hr
  exact hg.trans hr
end BCCK.SampleL2TimeSections
