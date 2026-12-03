module

public import PAM.HeatSourceConvolution

/-!
# Time integrability and earlier-time source equations

The terminal weighted absolute-convergence hypothesis also gives actual time
integrability of the original finite-row generator of the source convolution.
Every earlier time satisfies the same integral equation.
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical BigOperators

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (G : WeightedGraph V)

/-- The generator term in the signed-source integral equation is genuinely time
integrable; it is not assigned a value through the nonintegrable-integral convention. -/
theorem integrable_heatSourceConvolution_generator (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T : ℝ)
    (hterminal : ∀ x, Integrable
      (fun p : V × ℝ ↦ G.heatTransitionKernel (T-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T)))) (x : V) :
    Integrable (fun r ↦
      (∑ z ∈ G.neighbors x, G.transition x z * G.heatSourceConvolution h r z) -
        G.heatSourceConvolution h r x) (volume.restrict (Ioc 0 T)) := by
  by_cases hT : 0 ≤ T
  swap
  · have he : Ioc (0 : ℝ) T = ∅ := Ioc_eq_empty (not_lt.mpr (le_of_not_ge hT))
    simp only [he, Measure.restrict_empty]
    exact integrable_zero_measure
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  let F : V → ℝ → ℝ → ℝ := fun y s r ↦
    G.heatSourceGeneratorTriangle h x (y, s, r)
  have hF : Integrable (fun p : V × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
      (Measure.count.prod (ν.prod ν)) :=
    G.integrable_heatSourceGeneratorTriangle h hh T hT x (hterminal x)
  have hi (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (z : V) :=
    G.integrable_heatSource_earlier h hh T r hr.1 hr.2 z (hterminal z)
  apply (PAM.ConvolutionFubini.integrable_upper_integral hF).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hir : Integrable (fun p : V × ℝ ↦
      (G.heatTransitionRow (r-p.2) x p.1 - G.heatTransitionKernel (r-p.2) x p.1) *
        h p.2 p.1) (Measure.count.prod (volume.restrict (Ioc 0 r))) := by
    have hs := integrable_finsetSum (G.neighbors x)
      (fun z _ ↦ (hi r ⟨hr.1.le, hr.2⟩ z).const_mul (G.transition x z))
    convert hs.sub (hi r ⟨hr.1.le, hr.2⟩ x) using 1
    funext p
    simp only [heatTransitionRow, sub_mul, Finset.sum_mul, mul_assoc, Pi.sub_apply]
  calc
    (∫ y, ∫ s, F y s r ∂ν ∂Measure.count) = ∫ y, (∫ s in (0 : ℝ)..r,
        (G.heatTransitionRow (r-s) x y - G.heatTransitionKernel (r-s) x y) * h s y)
          ∂Measure.count := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y ↦
        PAM.ConvolutionFubini.integral_lower_triangle T r ⟨hr.1.le, hr.2⟩ _)
    _ = ∫ p : V × ℝ,
        (G.heatTransitionRow (r-p.2) x p.1 - G.heatTransitionKernel (r-p.2) x p.1) *
          h p.2 p.1 ∂(Measure.count.prod (volume.restrict (Ioc 0 r))) := by
      simp_rw [intervalIntegral.integral_of_le hr.1.le]
      exact (integral_prod _ hir).symm
    _ = _ := by
      simp only [heatTransitionRow, sub_mul, Finset.sum_mul, mul_assoc]
      rw [integral_sub (integrable_finsetSum _
        (fun z _ ↦ (hi r ⟨hr.1.le, hr.2⟩ z).const_mul (G.transition x z)))
        (hi r ⟨hr.1.le, hr.2⟩ x)]
      rw [integral_finsetSum _
        (fun z _ ↦ (hi r ⟨hr.1.le, hr.2⟩ z).const_mul (G.transition x z))]
      simp only [integral_const_mul, heatSourceConvolution]

/-- The same terminal weighted hypothesis gives the source equation at every earlier
nonnegative time, with the original finite transition row and generator. -/
theorem heatSourceConvolution_integral_equation_of_le (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T)
    (hterminal : ∀ x, Integrable
      (fun p : V × ℝ ↦ G.heatTransitionKernel (T-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T)))) (x : V) :
    G.heatSourceConvolution h r x = (∫ s in (0 : ℝ)..r, h s x) +
      ∫ s in (0 : ℝ)..r,
        (∑ z ∈ G.neighbors x, G.transition x z * G.heatSourceConvolution h s z) -
          G.heatSourceConvolution h s x :=
  G.heatSourceConvolution_integral_equation h hh r hr
    (fun z ↦ G.integrable_heatSource_earlier h hh T r hr hrT z (hterminal z)) x

end

end PAM.LocallyFiniteGraph.WeightedGraph
