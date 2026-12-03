module

public import PAM.HeatSourceBounds

/-!
# Integrability propagated from terminal weighted signed sources

The assumptions concern genuine product-measure integrability of the original
transition-mass kernel against a measurable signed source. Exponential comparison
propagates this condition to earlier times. The diagonal lower bound also recovers
ordinary time integrability of the source at each vertex. No spatial bound on the
source is assumed.
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
variable (G : WeightedGraph V)

/-- A terminal absolute-convergence hypothesis suffices for every earlier source
convolution, without requiring boundedness of the source. -/
theorem integrable_heatSource_earlier (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T)
    (x : V)
    (hT : Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (T - p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T)))) :
    Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (r - p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 r))) := by
  have hm : Measure.count.prod (volume.restrict (Ioc (0 : ℝ) r)) ≤
      (Measure.count : Measure V).prod (volume.restrict (Ioc 0 T)) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set volume
      (Ioc_subset_Ioc_right hrT))
  have hb := ((hT.mono_measure hm).norm.const_mul (Real.exp T))
  apply hb.mono' (G.measurable_heatSourceIntegrand h hh r x).aestronglyMeasurable
  have hs : ∀ᵐ p : V × ℝ ∂Measure.count.prod (volume.restrict (Ioc (0 : ℝ) r)),
      p.2 ∈ Ioc (0 : ℝ) r :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs] with p hp
  have hkr := G.heatTransitionKernel_nonneg (r - p.2) (sub_nonneg.mpr hp.2) x p.1
  have hkT := G.heatTransitionKernel_nonneg (T - p.2)
    (by linarith [hp.2]) x p.1
  have hc := G.heatTransitionKernel_time_comparison (r - p.2) (T - p.2)
    (sub_nonneg.mpr hp.2) (by linarith) x p.1
  have he : Real.exp ((T - p.2) - (r - p.2)) ≤ Real.exp T :=
    Real.exp_le_exp.mpr (by linarith)
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hkr, abs_of_nonneg hkT]
  calc
    _ ≤ (Real.exp ((T - p.2) - (r - p.2)) *
        G.heatTransitionKernel (T - p.2) x p.1) * |h p.2 p.1| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ (Real.exp T * G.heatTransitionKernel (T - p.2) x p.1) * |h p.2 p.1| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hkT) (abs_nonneg _)
    _ = _ := by ring

omit [MeasurableSingletonClass V] in
/-- Terminal weighted integrability at a vertex implies ordinary integrability of
the source there, using the original diagonal lower bound. -/
theorem integrable_heatSource_at_vertex (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T : ℝ) (x : V)
    (hT : Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (T - p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T)))) :
    Integrable (fun s ↦ h s x) (volume.restrict (Ioc 0 T)) := by
  have hx : Integrable (fun s ↦ G.heatTransitionKernel (T - s) x x * h s x)
      (volume.restrict (Ioc 0 T)) :=
    (Measure.ae_count_iff.mp hT.prod_right_ae) x
  apply (hx.norm.const_mul (Real.exp T)).mono' (hh x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have ht : 0 ≤ T - s := sub_nonneg.mpr hs.2
  have hk := G.heatTransitionKernel_nonneg (T - s) ht x x
  have hd : Real.exp (-T) ≤ G.heatTransitionKernel (T - s) x x := by
    calc
      Real.exp (-T) ≤ Real.exp (-(T-s)) :=
        Real.exp_le_exp.mpr (by linarith [hs.1])
      _ ≤ G.heatTransitionKernel (T-s) x x :=
        G.exp_neg_le_heatKernel_diagonal_mul_mass (T-s) ht x
  have he : 1 ≤ Real.exp T * G.heatTransitionKernel (T - s) x x := by
    calc
      1 = Real.exp T * Real.exp (-T) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (Real.exp_pos T).le
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hk]
  calc
    |h s x| = 1 * |h s x| := (one_mul _).symm
    _ ≤ (Real.exp T * G.heatTransitionKernel (T - s) x x) * |h s x| :=
      mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ = _ := by ring

end

end PAM.LocallyFiniteGraph.WeightedGraph
