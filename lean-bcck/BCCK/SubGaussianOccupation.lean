module
public import BCCK.SubGaussianTemporalIntegrability
public import BCCK.SourceHeatKernelProperties

/-! # The Green occupation criterion for the actual given diffusion -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.SubGaussianOccupation

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (D : SourceHeatKernelProperties.TransitionData μ p Ω)

/-- The positive-time integral of the given diffusion's probabilities of occupying the set. -/
def expectedOccupation (x : X) (A : Set X) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), D.law x (D.path t.toNNReal ⁻¹' A)

include k in
omit [MetricSpace X] in
/-- The actual occupation potential is the integral of the original order-one Green kernel. -/
theorem expectedOccupation_eq (x : X) (A : Set X) (hA : MeasurableSet A) :
    expectedOccupation μ p D x A = ∫⁻ y in A, RieszKernel.kernel 1 p x y ∂μ := by
  have hs : expectedOccupation μ p D x A =
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ y in A, ENNReal.ofReal (p t x y) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let : IsProbabilityMeasure (D.law x) := D.probability x
    have ht' := Real.toNNReal_pos.mpr ht
    have hrow := D.density t.toNNReal ht' x A hA
    rw [Real.coe_toNNReal t ht.le] at hrow
    have hi := (HeatL2Operator.integrable_kernel_row μ (p t) (k.mass t ht) x).integrableOn (s := A)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (k.nonneg t ht x)), ← hrow]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hs, lintegral_lintegral_swap]
  · apply lintegral_congr_ae
    filter_upwards with y
    simp only [RieszKernel.kernel, Real.Gamma_one, inv_one, ENNReal.ofReal_one, one_mul,
      sub_self,Real.rpow_zero]
  · exact (k.measurable.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd))).ennreal_ofReal.aemeasurable

omit [MetricSpace X] [SFinite μ] in
/-- For a jointly measurable version, the potential is the expectation of
the actual time spent in the set along the given path. -/
theorem expectedOccupation_eq_path (x : X) (A : Set X) (hA : MeasurableSet A)
    (hpath : Measurable (fun q : ℝ × Ω ↦ D.path q.1.toNNReal q.2)) :
    expectedOccupation μ p D x A =
      ∫⁻ ω, (∫⁻ t in Ioi (0:ℝ),
        A.indicator (fun _ ↦ (1:ℝ≥0∞)) (D.path t.toNNReal ω)) ∂D.law x := by
  let : IsProbabilityMeasure (D.law x) := D.probability x
  let F := fun q : ℝ × Ω ↦ A.indicator (fun _ ↦ (1:ℝ≥0∞)) (D.path q.1.toNNReal q.2)
  have hF : Measurable F := (measurable_const.indicator hA).comp hpath
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ ω, F (t,ω) ∂D.law x := by
      apply lintegral_congr_ae
      filter_upwards with t
      have he : (fun ω ↦ F (t,ω)) =
          (D.path t.toNNReal ⁻¹' A).indicator (fun _ ↦ (1:ℝ≥0∞)) := rfl
      rw [he,lintegral_indicator (D.measurable_path t.toNNReal hA),lintegral_const,
        one_mul, Measure.restrict_apply_univ]
    _ = _ := lintegral_lintegral_swap hF.aemeasurable

variable (dh dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y : X, c * (t ^ (-dh/dw) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1/(dw-1))))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y : X, p t x y ≤ C*t^(-dh/dw))

include k hdw hc hC hl hu in
/-- For every start and measurable target of finite positive mass, the actual
mean occupation is finite exactly in the source transient regime. -/
theorem expectedOccupation_lt_top_iff (x : X) (A : Set X) (hA : MeasurableSet A)
    (hApos : 0 < μ A) (hAfin : μ A < ⊤) :
    expectedOccupation μ p D x A < ⊤ ↔ dw < dh := by
  have hdw0 := zero_lt_one.trans hdw
  constructor
  · intro hf
    by_contra! hn
    have hAll (y : X) := SubGaussianTemporalIntegrability.kernel_eq_top
      p dh dw c C hdw hc hC hl x y (γ := 1) one_pos ((div_le_one₀ hdw0).mpr hn)
    rw [expectedOccupation_eq μ p k D x A hA] at hf
    simp_rw [hAll, lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hApos.ne'] at hf
    exact (lt_irrefl _ hf)
  · intro hr
    have hs : expectedOccupation μ p D x A =
        ∫⁻ t in Ioi (0:ℝ), ∫⁻ y in A, ENNReal.ofReal (p t x y) ∂μ := by
      rw [expectedOccupation_eq μ p k D x A hA]
      have hm : AEMeasurable (fun q : ℝ × X ↦ ENNReal.ofReal (p q.1 x q.2))
          ((volume.restrict (Ioi 0)).prod (μ.restrict A)) :=
        (k.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal.aemeasurable
      rw [lintegral_lintegral_swap hm]
      apply lintegral_congr_ae
      filter_upwards with y
      simp only [RieszKernel.kernel,Real.Gamma_one,inv_one,ENNReal.ofReal_one,one_mul,
        sub_self,Real.rpow_zero]
    let f := fun t : ℝ ↦ ∫⁻ y in A, ENNReal.ofReal (p t x y) ∂μ
    have h12 : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · intro h
        rcases h with h | h
        · exact h.1
        · exact zero_lt_one.trans h
      · intro h
        rcases le_or_gt x 1 with hx | hx
        · exact Or.inl ⟨h,hx⟩
        · exact Or.inr hx
    rw [hs, ← h12, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hsmall : (∫⁻ t in Ioc (0:ℝ) 1, f t) ≤ 1 := by
      calc
        _ ≤ ∫⁻ _t in Ioc (0:ℝ) 1, (1:ℝ≥0∞) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          calc
            _ ≤ ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ :=
              lintegral_mono' Measure.restrict_le_self le_rfl
            _ = 1 := by
              rw [← ofReal_integral_eq_lintegral_ofReal
                (HeatL2Operator.integrable_kernel_row μ (p t) (k.mass t ht.1) x)
                (Eventually.of_forall (k.nonneg t ht.1 x)), k.mass t ht.1 x, ENNReal.ofReal_one]
        _ = 1 := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num
    have hlarge : (∫⁻ t in Ioi (1:ℝ), f t) < ⊤ := by
      let g := fun t : ℝ ↦ (C*μ.real A)*t^(-dh/dw)
      have hbound : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), f t ≤ ENNReal.ofReal (g t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        calc
          _ ≤ ∫⁻ _y in A, ENNReal.ofReal (C*t^(-dh/dw)) ∂μ :=
            lintegral_mono (fun y ↦ ENNReal.ofReal_le_ofReal (hu t (zero_lt_one.trans ht) x y))
          _ = ENNReal.ofReal (g t) := by
            rw [lintegral_const, Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hAfin.ne,
              ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg (zero_lt_one.trans ht).le _))]
            congr 1
            change (C*t^(-dh/dw))*(μ A).toReal =
              (C*(μ A).toReal)*t^(-dh/dw)
            ring
      have hrp : -dh/dw < -1 := by
        rw [neg_div]
        exact neg_lt_neg ((one_lt_div₀ hdw0).mpr hr)
      have hi := (integrableOn_Ioi_rpow_of_lt hrp zero_lt_one).const_mul (C*μ.real A)
      have hn : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), 0 ≤ g t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg)
          (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
      exact (lintegral_mono_ae hbound).trans_lt ((hasFiniteIntegral_iff_ofReal hn).mp hi.2)
    exact ENNReal.add_lt_top.mpr ⟨hsmall.trans_lt (by norm_num),hlarge⟩

end BCCK.SubGaussianOccupation
