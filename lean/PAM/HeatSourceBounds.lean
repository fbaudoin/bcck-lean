module

public import PAM.HeatKernelIntegralBounds
public import PAM.ConvolutionFubini

/-!
# Weighted absolute convergence for the deterministic source term

The terminal kernel-weighted absolute integral controls the time triangle of the
original graph generator. No spatial boundedness of the signed source is assumed.
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The source times the original generator kernel on the strict time triangle. -/
def heatSourceGeneratorTriangle (h : ℝ → V → ℝ) (x : V) (p : V × (ℝ × ℝ)) : ℝ :=
  if p.2.1 < p.2.2 then
    (G.heatTransitionRow (p.2.2 - p.2.1) x p.1 -
      G.heatTransitionKernel (p.2.2 - p.2.1) x p.1) * h p.2.1 p.1 else 0

/-- The manuscript's integrated generator estimate after translating source time. -/
theorem integral_norm_shifted_heatSourceGenerator_le (T s a : ℝ) (hs : 0 ≤ s)
    (hsT : s ≤ T) (x y : V) :
    (∫ r in s..T, ‖(G.heatTransitionRow (r-s) x y -
      G.heatTransitionKernel (r-s) x y) * a‖) ≤
      (Real.exp T * (1+T)) * ‖G.heatTransitionKernel (T-s) x y * a‖ := by
  simp_rw [norm_mul, Real.norm_eq_abs]
  rw [intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_comp_sub_right
    (fun r ↦ |G.heatTransitionRow r x y - G.heatTransitionKernel r x y|) s, sub_self]
  have hk := G.heatTransitionKernel_nonneg (T-s) (sub_nonneg.mpr hsT) x y
  rw [abs_of_nonneg hk]
  have hb := G.integral_abs_heatTransitionKernel_generator_le (T-s)
    (sub_nonneg.mpr hsT) x y
  have he : Real.exp (T-s) * (1+(T-s)) ≤ Real.exp T * (1+T) := by
    apply mul_le_mul
    · exact Real.exp_le_exp.mpr (by linarith)
    · linarith
    · linarith
    · exact (Real.exp_pos T).le
  calc
    _ ≤ (Real.exp (T-s) * (1+(T-s)) * G.heatTransitionKernel (T-s) x y) * |a| :=
      mul_le_mul_of_nonneg_right hb (abs_nonneg a)
    _ ≤ (Real.exp T * (1+T) * G.heatTransitionKernel (T-s) x y) * |a| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hk) (abs_nonneg a)
    _ = _ := by ring

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

/-- Measurability of the signed source times the terminal kernel coefficient. -/
theorem measurable_heatSourceIntegrand (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T : ℝ) (x : V) :
    Measurable (fun p : V × ℝ ↦ G.heatTransitionKernel (T-p.2) x p.1 * h p.2 p.1) := by
  apply measurable_from_prod_countable_right
  intro y
  exact ((G.continuous_heatTransitionKernel x y).measurable.comp
    (measurable_const.sub measurable_id)).mul (hh y)

/-- The generator triangle is measurable for every vertexwise measurable source. -/
theorem measurable_heatSourceGeneratorTriangle (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (x : V) :
    Measurable (G.heatSourceGeneratorTriangle h x) := by
  apply measurable_from_prod_countable_right
  intro y
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
  · exact (((G.continuous_heatTransitionRow x y).measurable.comp
      (measurable_snd.sub measurable_fst)).sub
      ((G.continuous_heatTransitionKernel x y).measurable.comp
        (measurable_snd.sub measurable_fst))).mul ((hh y).comp measurable_fst)
  · exact measurable_const

/-- Absolute convergence at the terminal time makes the generator's entire source-time
triangle genuinely product integrable. The only source regularity is vertexwise measurability. -/
theorem integrable_heatSourceGeneratorTriangle (h : ℝ → V → ℝ)
    (hh : ∀ y, Measurable (fun s ↦ h s y)) (T : ℝ) (hT : 0 ≤ T) (x : V)
    (hterminal : Integrable
      (fun p : V × ℝ ↦ G.heatTransitionKernel (T-p.2) x p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T)))) :
    Integrable (G.heatSourceGeneratorTriangle h x)
      (Measure.count.prod ((volume.restrict (Ioc 0 T)).prod
        (volume.restrict (Ioc 0 T)))) := by
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  have hm := G.measurable_heatSourceGeneratorTriangle h hh x
  have hma : Measurable (fun p : (V × ℝ) × ℝ ↦
      G.heatSourceGeneratorTriangle h x (p.1.1, p.1.2, p.2)) :=
    hm.comp MeasurableEquiv.prodAssoc.measurable
  have hsection (y : V) (s : ℝ) : Integrable
      (fun r ↦ G.heatSourceGeneratorTriangle h x (y, s, r)) ν := by
    have hc : Continuous (fun r ↦
        (G.heatTransitionRow (r-s) x y - G.heatTransitionKernel (r-s) x y) * h s y) :=
      (((G.continuous_heatTransitionRow x y).comp (continuous_id.sub continuous_const)).sub
        ((G.continuous_heatTransitionKernel x y).comp
          (continuous_id.sub continuous_const))).mul continuous_const
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (hc.intervalIntegrable (μ := volume) 0 T)
    exact hi.indicator measurableSet_Ioi
  have hb (y : V) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) :
      (∫ r, ‖G.heatSourceGeneratorTriangle h x (y, s, r)‖ ∂ν) ≤
        (Real.exp T * (1+T)) * ‖G.heatTransitionKernel (T-s) x y * h s y‖ := by
    have heq : (fun r ↦ ‖G.heatSourceGeneratorTriangle h x (y, s, r)‖) =
        fun r ↦ if s < r then ‖(G.heatTransitionRow (r-s) x y -
          G.heatTransitionKernel (r-s) x y) * h s y‖ else 0 := by
      ext r
      simp only [heatSourceGeneratorTriangle]
      split_ifs <;> simp
    rw [heq]
    change (∫ r in Ioc (0 : ℝ) T, _) ≤ _
    rw [PAM.ConvolutionFubini.integral_upper_triangle T s ⟨hs.1.le, hs.2⟩]
    exact G.integral_norm_shifted_heatSourceGenerator_le T s (h s y) hs.1.le hs.2 x y
  have hmem : ∀ᵐ p : V × ℝ ∂Measure.count.prod ν, p.2 ∈ Ioc (0 : ℝ) T := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr
    exact Filter.Eventually.of_forall (fun _ ↦ ae_restrict_mem measurableSet_Ioc)
  have hint : Integrable
      (fun p : (V × ℝ) ↦ ∫ r, ‖G.heatSourceGeneratorTriangle h x
        (p.1, p.2, r)‖ ∂ν) (Measure.count.prod ν) := by
    apply (hterminal.norm.const_mul (Real.exp T * (1+T))).mono'
      hma.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hmem] with p hp
    have hi : 0 ≤ ∫ r, ‖G.heatSourceGeneratorTriangle h x (p.1, p.2, r)‖ ∂ν :=
      integral_nonneg (fun r ↦ norm_nonneg
        (G.heatSourceGeneratorTriangle h x (p.1, p.2, r)))
    rw [Real.norm_eq_abs, abs_of_nonneg hi]
    exact hb p.1 p.2 hp
  have ha : Integrable (fun p : (V × ℝ) × ℝ ↦
      G.heatSourceGeneratorTriangle h x (p.1.1, p.1.2, p.2))
      ((Measure.count.prod ν).prod ν) := by
    apply (integrable_prod_iff hma.aestronglyMeasurable).mpr
    exact ⟨Filter.Eventually.of_forall (fun p ↦ hsection p.1 p.2), hint⟩
  exact ((measurePreserving_prodAssoc Measure.count ν ν).integrable_comp
    hm.aestronglyMeasurable).mp ha

end

end PAM.LocallyFiniteGraph.WeightedGraph
