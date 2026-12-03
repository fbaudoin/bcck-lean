module

public import PAM.HeatSourceBounds
public import PAM.HeatSourceIntegrability
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The deterministic signed-source integral equation

Terminal kernel-weighted absolute integrability, rather than a bounded source,
justifies all exchanges. The result is conditional deterministic analysis; it
does not identify a stochastic covariance with the convolution.
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical BigOperators

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (G : WeightedGraph V)

/-- The original transition-mass kernel convolved with a real signed source.
The integrability conditions in the theorems exclude nonintegrable default values. -/
def heatSourceConvolution (h : ℝ → V → ℝ) (t : ℝ) (x : V) : ℝ :=
  ∫ p : V × ℝ, G.heatTransitionKernel (t-p.2) x p.1 * h p.2 p.1
    ∂(Measure.count.prod (volume.restrict (Ioc 0 t)))

/-- Actual product integrability gives the manuscript's spatial sum of time integrals. -/
theorem heatSourceConvolution_eq_tsum (h : ℝ → V → ℝ) (t : ℝ) (ht : 0 ≤ t) (x : V)
    (hi : Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (t-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 t)))) :
    G.heatSourceConvolution h t x =
      ∑' y, ∫ s in (0 : ℝ)..t, G.heatTransitionKernel (t-s) x y * h s y := by
  rw [heatSourceConvolution, integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    intervalIntegral.integral_of_le ht]

omit [Countable V] in
/-- In particular, the sum of the integrals of absolute values is finite. -/
theorem summable_heatSource_integral_norm (h : ℝ → V → ℝ) (t : ℝ) (ht : 0 ≤ t) (x : V)
    (hi : Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (t-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 t)))) :
    Summable (fun y ↦ ∫ s in (0 : ℝ)..t,
      ‖G.heatTransitionKernel (t-s) x y * h s y‖) := by
  simp_rw [intervalIntegral.integral_of_le ht]
  exact (integrable_count_iff.mp hi.integral_norm_prod_left).of_norm

/-- The equivalent time integral of the spatial series, with a justified exchange. -/
theorem heatSourceConvolution_eq_integral_tsum (h : ℝ → V → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (x : V)
    (hi : Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (t-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 t)))) :
    G.heatSourceConvolution h t x =
      ∫ s in (0 : ℝ)..t, ∑' y, G.heatTransitionKernel (t-s) x y * h s y := by
  rw [heatSourceConvolution, integral_prod_symm _ hi, intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with s hs
  rw [integral_countable hs]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

omit [MeasurableSingletonClass V] [Countable V] in
private theorem integrable_generator_source (h : ℝ → V → ℝ) (t : ℝ) (x : V)
    (hi : ∀ z, Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (t-p.2) z p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 t)))) :
    Integrable (fun p : V × ℝ ↦
      (G.heatTransitionRow (t-p.2) x p.1 - G.heatTransitionKernel (t-p.2) x p.1) *
        h p.2 p.1) (Measure.count.prod (volume.restrict (Ioc 0 t))) := by
  have hs := integrable_finsetSum (G.neighbors x)
    (fun z _ ↦ (hi z).const_mul (G.transition x z))
  convert hs.sub (hi x) using 1
  funext p
  simp only [heatTransitionRow, sub_mul, Finset.sum_mul, mul_assoc, Pi.sub_apply]

omit [MeasurableSingletonClass V] [Countable V] in
private theorem integral_generator_source (h : ℝ → V → ℝ) (t : ℝ) (x : V)
    (hi : ∀ z, Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (t-p.2) z p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 t)))) :
    (∫ p : V × ℝ,
      (G.heatTransitionRow (t-p.2) x p.1 - G.heatTransitionKernel (t-p.2) x p.1) *
        h p.2 p.1 ∂(Measure.count.prod (volume.restrict (Ioc 0 t)))) =
      (∑ z ∈ G.neighbors x, G.transition x z * G.heatSourceConvolution h t z) -
        G.heatSourceConvolution h t x := by
  simp only [heatTransitionRow, sub_mul, Finset.sum_mul, mul_assoc]
  rw [integral_sub (integrable_finsetSum _
    (fun z _ ↦ (hi z).const_mul (G.transition x z))) (hi x)]
  rw [integral_finsetSum _ (fun z _ ↦ (hi z).const_mul (G.transition x z))]
  simp only [integral_const_mul, heatSourceConvolution]

omit [MeasurableSingletonClass V] [Countable V] in
/-- The real finite row in the source equation is exactly the original physical Laplacian. -/
theorem ofReal_heatSourceConvolution_generator (h : ℝ → V → ℝ) (t : ℝ) (x : V) :
    (((∑ z ∈ G.neighbors x, G.transition x z * G.heatSourceConvolution h t z) -
      G.heatSourceConvolution h t x : ℝ) : ℂ) =
      G.laplacian (fun z ↦ (G.heatSourceConvolution h t z : ℂ)) x := by
  rw [G.laplacian_eq_transitionAction_sub]
  simp only [transitionAction, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Weighted absolute convergence at a single terminal time suffices for the deterministic
source integral equation at that time. The source may be signed and spatially unbounded. -/
theorem heatSourceConvolution_integral_equation (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T : ℝ) (hT : 0 ≤ T)
    (hterminal : ∀ x, Integrable
      (fun p : V × ℝ ↦ G.heatTransitionKernel (T-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T)))) (x : V) :
    G.heatSourceConvolution h T x = (∫ s in (0 : ℝ)..T, h s x) +
      ∫ r in (0 : ℝ)..T,
        (∑ z ∈ G.neighbors x, G.transition x z * G.heatSourceConvolution h r z) -
          G.heatSourceConvolution h r x := by
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  let F : V → ℝ → ℝ → ℝ := fun y s r ↦
    G.heatSourceGeneratorTriangle h x (y, s, r)
  have hF : Integrable (fun p : V × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
      (Measure.count.prod (ν.prod ν)) :=
    G.integrable_heatSourceGeneratorTriangle h hh T hT x (hterminal x)
  have hJ := PAM.ConvolutionFubini.integrable_source_lower hF
  have hmem : ∀ᵐ p : V × ℝ ∂Measure.count.prod ν, p.2 ∈ Ioc (0 : ℝ) T := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr
    exact Filter.Eventually.of_forall (fun _ ↦ ae_restrict_mem measurableSet_Ioc)
  have hsplit : (fun p : V × ℝ ↦
      G.heatTransitionKernel (T-p.2) x p.1 * h p.2 p.1) =ᵐ[Measure.count.prod ν]
      (fun p ↦ (if x = p.1 then h p.2 p.1 else 0) + ∫ r, F p.1 p.2 r ∂ν) := by
    filter_upwards [hmem] with p hp
    have hj : (∫ r, F p.1 p.2 r ∂ν) =
        (G.heatTransitionKernel (T-p.2) x p.1 - (if x = p.1 then 1 else 0)) *
          h p.2 p.1 := by
      change (∫ r in Ioc (0 : ℝ) T, if p.2 < r then _ else 0) = _
      rw [PAM.ConvolutionFubini.integral_upper_triangle T p.2 ⟨hp.1.le, hp.2⟩]
      dsimp only
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right
          (fun u ↦ G.heatTransitionRow u x p.1 - G.heatTransitionKernel u x p.1),
        sub_self]
      have hk := G.heatTransitionKernel_eq_delta_add_integral (T-p.2) x p.1
      congr 1
      linarith
    rw [hj]
    split_ifs <;> ring
  have hd : Integrable (fun p : V × ℝ ↦ if x = p.1 then h p.2 p.1 else 0)
      (Measure.count.prod ν) := by
    apply ((hterminal x).sub hJ).congr
    filter_upwards [hsplit] with p hp
    dsimp only [Pi.sub_apply]
    linarith
  have hdelta : (∫ p : V × ℝ, (if x = p.1 then h p.2 p.1 else 0)
      ∂(Measure.count.prod ν)) = ∫ s in (0 : ℝ)..T, h s x := by
    rw [integral_prod _ hd]
    have he : (fun y ↦ ∫ s, (if x = y then h s y else 0) ∂ν) =
        fun y ↦ if y = x then (∫ s, h s x ∂ν) else 0 := by
      funext y
      by_cases hy : y = x
      · subst y; simp
      · simp [hy, Ne.symm hy]
    rw [he]
    change (∫ y, ({x} : Set V).indicator (fun _ ↦ ∫ s, h s x ∂ν) y ∂Measure.count) = _
    rw [integral_indicator (measurableSet_singleton x), integral_singleton]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact (intervalIntegral.integral_of_le hT).symm
  have hi (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (z : V) :=
    G.integrable_heatSource_earlier h hh T r hr.1 hr.2 z (hterminal z)
  have hinner : ∀ᵐ r ∂ν, (∫ y, ∫ s, F y s r ∂ν ∂Measure.count) =
      (∑ z ∈ G.neighbors x, G.transition x z * G.heatSourceConvolution h r z) -
        G.heatSourceConvolution h r x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hir := G.integrable_generator_source h r x (hi r ⟨hr.1.le, hr.2⟩)
    calc
      _ = ∫ y, (∫ s in (0 : ℝ)..r,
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
      _ = _ := G.integral_generator_source h r x (hi r ⟨hr.1.le, hr.2⟩)
  change (∫ p : V × ℝ, _ ∂(Measure.count.prod ν)) = _
  rw [integral_congr_ae hsplit, integral_add hd hJ, hdelta]
  congr 1
  rw [integral_prod _ hJ, PAM.ConvolutionFubini.integral_source_time_swap hF,
    integral_congr_ae hinner, intervalIntegral.integral_of_le hT]

end

end PAM.LocallyFiniteGraph.WeightedGraph
