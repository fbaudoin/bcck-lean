module
public import BCCK.SourceHuntProperAssociation
public import BCCK.MarkovPastProduct

/-! # A single original path crossing is bounded by the original heat pairing -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section

namespace BCCK.HeatPathCrossingBound

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (hadapt : Adapted d.filtration d.path)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState d.law d.filtration d.path)

include k s hadapt hsmp in
/-- Two genuine original form cutoffs dominate the event of a grid jump
between their respective unit sets under any bounded starting heat row. -/
theorem crossing_le (x : X) (t h : ℝ≥0) (ht : 0 < t) (hh : 0 < h)
    (D : ℝ) (hbound : ∀ y, p t x y ≤ D)
    (U V : Set X) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (a b : Lp ℝ 2 μ) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfa : (a : X → ℝ) =ᵐ[μ] f) (hgb : (b : X → ℝ) =ᵐ[μ] g)
    (hfU : EqOn f 1 U) (hgV : EqOn g 1 V)
    (hf01 : ∀ y, f y ∈ Icc 0 1) (hg01 : ∀ y, g y ∈ Icc 0 1) :
    d.law x {ω | d.path t ω ∈ U ∧ d.path (t+h) ω ∈ V} ≤
      ENNReal.ofReal (D * inner ℝ a (s.operator h b)) := by
  let : ∀ y, IsProbabilityMeasure (d.law y) := d.probability
  let A := {ω | d.path t ω ∈ U ∧ d.path (t+h) ω ∈ V}
  have hA : MeasurableSet A := (d.measurable_path t hU).inter (d.measurable_path (t+h) hV)
  let G := fun y ↦ ∫ z, p h y z * g z ∂μ
  have hG : Measurable G := by
    have hM : Measurable (fun a : X × X ↦ p h a.1 a.2 * g a.2) :=
      (k.measurable.comp (measurable_const.prodMk measurable_id)).mul (hg.comp measurable_snd)
    exact hM.stronglyMeasurable.integral_prod_right'.measurable
  have hG0 (y : X) : 0 ≤ G y :=
    integral_nonneg fun z ↦ mul_nonneg (k.nonneg h (NNReal.coe_pos.mpr hh) y z) (hg01 z).1
  have heq : (s.operator h b : X → ℝ) =ᵐ[μ] G := by
    refine (s.kernel h hh b).trans (Eventually.of_forall fun y ↦ integral_congr_ae ?_)
    exact hgb.mono fun z hz ↦ congrArg (p h y z * ·) hz
  have hprod : Integrable (fun y ↦ f y * G y) μ := by
    apply ((Lp.memLp a).mul (Lp.memLp (s.operator h b)) |> memLp_one_iff_integrable.mp).congr
    filter_upwards [hfa, heq] with y hy hz
    change a y * (s.operator h b) y = f y * G y
    rw [hy, hz]
  have hpair : (∫ y, f y * G y ∂μ) = inner ℝ a (s.operator h b) := by
    rw [PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hfa, heq] with y hy hz
    rw [hy, hz]
  have hgbound (y : X) : ‖g y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg01 y).1]
    exact (hg01 y).2
  have hfbound (y : X) : ‖f y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 y).1]
    exact (hf01 y).2
  obtain ⟨hi, _, hmark⟩ := MarkovPastProduct.integral_product d.law d.filtration d.path hsmp
    x t h hh g hg 1 zero_le_one hgbound (f ∘ d.path t) (hf.comp (hadapt t)) 1
    (fun ω ↦ hfbound (d.path t ω))
  simp_rw [SourceHuntProperAssociation.integral_eq_heat μ p k d h hh _ g hg] at hmark
  have hle : (d.law x).real A ≤ D * inner ℝ a (s.operator h b) := calc
    (d.law x).real A = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂d.law x :=
      (integral_indicator_one hA).symm
    _ ≤ ∫ ω, f (d.path t ω) * g (d.path (t+h) ω) ∂d.law x := by
      apply integral_mono (integrable_const 1 |>.indicator hA) hi
      intro ω
      change A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ f (d.path t ω) * g (d.path (t+h) ω)
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, hfU hω.1, hgV hω.2]
        norm_num
      · rw [indicator_of_notMem hω]
        exact mul_nonneg (hf01 _).1 (hg01 _).1
    _ = ∫ ω, (f (d.path t ω) * G (d.path t ω)) ∂d.law x := hmark
    _ = ∫ y, p t x y * (f y * G y) ∂μ :=
      SourceHuntProperAssociation.integral_eq_heat μ p k d t ht x _ (hf.mul hG)
    _ ≤ ∫ y, D * (f y * G y) ∂μ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun y ↦
          mul_nonneg (k.nonneg t (NNReal.coe_pos.mpr ht) x y) (mul_nonneg (hf01 y).1 (hG0 y))
      · exact hprod.const_mul D
      · exact Eventually.of_forall fun y ↦ mul_le_mul_of_nonneg_right (hbound y)
          (mul_nonneg (hf01 y).1 (hG0 y))
    _ = D * inner ℝ a (s.operator h b) := by rw [integral_const_mul, hpair]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (d.law x) A)]
  exact ENNReal.ofReal_le_ofReal hle

end BCCK.HeatPathCrossingBound
