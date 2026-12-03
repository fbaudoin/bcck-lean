module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Probability.Kernel.Composition.WithDensity
/-!
# Composition of genuine bounded continuous densities

Finite-measure averaging preserves endpoint continuity. Nonnegative Tonelli
identifies the actual density of a measure bind. Original full support then
upgrades equality of continuous densities from almost everywhere to every
point of an open continuity domain.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.ContinuousDensityComposition
variable {A X : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]

omit [BorelSpace X] [SecondCountableTopology X] in
theorem continuousOn_average (ν : Measure A) [IsFiniteMeasure ν]
    (f : A → X → ℝ) (hf : Measurable (Function.uncurry f)) (M : ℝ)
    (hM : ∀ a y, ‖f a y‖ ≤ M) (U : Set X)
    (hc : ∀ a, ContinuousOn (f a) U) :
    ContinuousOn (fun y ↦ ∫ a, f a y ∂ν) U := by
  apply continuousOn_of_dominated (bound := fun _ ↦ M)
  · intro y _
    exact (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · intro y _
    exact Eventually.of_forall (fun a ↦ hM a y)
  · exact integrable_const M
  · exact Eventually.of_forall hc

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem bind_density (μ : Measure X) [SigmaFinite μ] (ν : Measure A) [IsFiniteMeasure ν]
    (κ : Kernel A X) (f : A → X → ℝ) (hf : Measurable (Function.uncurry f))
    (hn : ∀ a y, 0 ≤ f a y) (M : ℝ) (hM : ∀ a y, ‖f a y‖ ≤ M)
    (hid : ∀ a, κ a = μ.withDensity (fun y ↦ ENNReal.ofReal (f a y))) :
    ν.bind κ = μ.withDensity (fun y ↦ ENNReal.ofReal (∫ a, f a y ∂ν)) := by
  have hi (y : X) : Integrable (fun a ↦ f a y) ν :=
    Integrable.of_bound (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      M (Eventually.of_forall (fun a ↦ hM a y))
  ext S hS
  rw [Measure.bind_apply hS κ.aemeasurable,withDensity_apply _ hS]
  simp_rw [hid,withDensity_apply _ hS]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro y
    exact (ofReal_integral_eq_lintegral_ofReal (hi y)
      (Eventually.of_forall (fun a ↦ hn a y))).symm
  · exact hf.ennreal_ofReal.aemeasurable

omit [BorelSpace X] [SecondCountableTopology X] in
theorem eqOn_of_density_eq (μ : Measure X) [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hnf : ∀ y, 0 ≤ f y) (hng : ∀ y, 0 ≤ g y)
    (he : μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (U : Set X) (hU : IsOpen U) (hfc : ContinuousOn f U) (hgc : ContinuousOn g U) :
    EqOn f g U := by
  have hae := (withDensity_eq_iff_of_sigmaFinite
    hf.ennreal_ofReal.aemeasurable hg.ennreal_ofReal.aemeasurable).mp he
  have hr : f =ᵐ[μ] g := by
    filter_upwards [hae] with y hy
    have h := congrArg ENNReal.toReal hy
    simpa only [ENNReal.toReal_ofReal (hnf y),ENNReal.toReal_ofReal (hng y)] using h
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hr) hU hfc hgc

end BCCK.ContinuousDensityComposition
