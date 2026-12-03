module

public import PAM.FixedSignIntegrability
public import PAM.HeatSourceEquationRegularity

/-!
# Fixed-sign sources and terminal weighted absolute convergence

For the original transition-mass kernel, actual integrability of each weighted
time section and unconditional convergence of the integrated spatial series imply
terminal product integrability when each source section has a fixed sign. The
sign may depend on the vertex; the source need not be spatially bounded.
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical BigOperators

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (G : WeightedGraph V)

/-- Fixed sign is required only almost everywhere in time and may vary with the source vertex.
Actual integrability of every weighted section excludes default values of divergent integrals. -/
theorem integrable_heatSource_of_summable_fixedSign (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T : ℝ) (hT : 0 ≤ T) (x : V)
    (hsection : ∀ y, Integrable
      (fun s ↦ G.heatTransitionKernel (T-s) x y * h s y)
      (volume.restrict (Ioc 0 T)))
    (hsign : ∀ y, (∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ h s y) ∨
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), h s y ≤ 0))
    (hsum : Summable (fun y ↦ ∫ s in (0 : ℝ)..T,
      G.heatTransitionKernel (T-s) x y * h s y)) :
    Integrable (fun p : V × ℝ ↦ G.heatTransitionKernel (T-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T))) := by
  apply PAM.FixedSignIntegrability.integrable_prod_of_fixedSign
    (G.measurable_heatSourceIntegrand h hh T x).aestronglyMeasurable hsection
  · intro y
    rcases hsign y with hy | hy
    · left
      filter_upwards [hy, ae_restrict_mem measurableSet_Ioc] with s hs hst
      exact mul_nonneg (G.heatTransitionKernel_nonneg (T-s)
        (sub_nonneg.mpr hst.2) x y) hs
    · right
      filter_upwards [hy, ae_restrict_mem measurableSet_Ioc] with s hs hst
      exact mul_nonpos_of_nonneg_of_nonpos (G.heatTransitionKernel_nonneg (T-s)
        (sub_nonneg.mpr hst.2) x y) hs
  · simpa only [intervalIntegral.integral_of_le hT] using hsum

/-- Under section integrability and fixed signs, unconditional convergence of the integrated
real series is equivalent to genuine terminal product integrability. -/
theorem integrable_heatSource_iff_summable_fixedSign (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T : ℝ) (hT : 0 ≤ T) (x : V)
    (hsection : ∀ y, Integrable
      (fun s ↦ G.heatTransitionKernel (T-s) x y * h s y)
      (volume.restrict (Ioc 0 T)))
    (hsign : ∀ y, (∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ h s y) ∨
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), h s y ≤ 0)) :
    Integrable (fun p : V × ℝ ↦ G.heatTransitionKernel (T-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T))) ↔
      Summable (fun y ↦ ∫ s in (0 : ℝ)..T,
        G.heatTransitionKernel (T-s) x y * h s y) := by
  constructor
  · intro hi
    simp only [intervalIntegral.integral_of_le hT]
    exact (integrable_count_iff.mp hi.integral_prod_left).of_norm
  · exact G.integrable_heatSource_of_summable_fixedSign h hh T hT x hsection hsign

/-- Fixed-sign section assumptions and unconditional convergence at every terminal vertex
suffice for the original deterministic source equation at every earlier nonnegative time. -/
theorem heatSourceConvolution_integral_equation_of_summable_fixedSign (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T)
    (hsection : ∀ x y, Integrable
      (fun s ↦ G.heatTransitionKernel (T-s) x y * h s y)
      (volume.restrict (Ioc 0 T)))
    (hsign : ∀ y, (∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ h s y) ∨
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), h s y ≤ 0))
    (hsum : ∀ x, Summable (fun y ↦ ∫ s in (0 : ℝ)..T,
      G.heatTransitionKernel (T-s) x y * h s y)) (x : V) :
    G.heatSourceConvolution h r x = (∫ s in (0 : ℝ)..r, h s x) +
      ∫ s in (0 : ℝ)..r,
        (∑ z ∈ G.neighbors x, G.transition x z * G.heatSourceConvolution h s z) -
          G.heatSourceConvolution h s x :=
  G.heatSourceConvolution_integral_equation_of_le h hh T r hr hrT
    (fun z ↦ G.integrable_heatSource_of_summable_fixedSign h hh T (hr.trans hrT) z
      (hsection z) hsign (hsum z)) x

end

end PAM.LocallyFiniteGraph.WeightedGraph
