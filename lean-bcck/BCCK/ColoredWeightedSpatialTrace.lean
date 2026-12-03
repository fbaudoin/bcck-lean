module
public import BCCK.SourceColoredCompetitorLocalIntegrability

/-! # Spatial trace of the original signed colored integrands -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredWeightedSpatialTrace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable {K : X → X → ℝ≥0∞}

/-- A product lower bound on the true covariance controls the global weighted
absolute trace of each individual admissible signed spatial test. -/
theorem weighted_mass_bound {f w : X → ℝ} (hf : Measurable f) (hw : Measurable w)
    (hw₀ : ∀ y, 0 ≤ w y) (a : ℝ≥0∞)
    (hcov : ∀ y z, a * ENNReal.ofReal (w y) * ENNReal.ofReal (w z) ≤
      AdmissibleTests.covariance μ K y z) :
    a * (∫⁻ y, ENNReal.ofReal |w y * f y| ∂μ)^2 ≤ AdmissibleTests.energy μ K f := by
  let g : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |w y * f y|
  have hg : Measurable g := by
    have h : Measurable (fun y ↦ w y * f y) := hw.mul hf
    simpa only [g, Real.norm_eq_abs] using h.norm.ennreal_ofReal
  change a * (∫⁻ y, g y ∂μ)^2 ≤ _
  rw [pow_two, ← mul_assoc, ← lintegral_const_mul a hg,
    ← lintegral_lintegral_mul (hg.const_mul a).aemeasurable hg.aemeasurable]
  apply lintegral_mono
  intro y
  apply lintegral_mono
  intro z
  simp only [g, abs_mul, abs_of_nonneg (hw₀ _), ENNReal.ofReal_mul (hw₀ _)]
  calc
    (a * (ENNReal.ofReal (w y) * ENNReal.ofReal |f y|)) *
        (ENNReal.ofReal (w z) * ENNReal.ofReal |f z|) =
        (ENNReal.ofReal |f y| * ENNReal.ofReal |f z|) *
          (a * ENNReal.ofReal (w y) * ENNReal.ofReal (w z)) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact hcov y z

/-- Each individual admissible signed test has a finite absolute trace for the
same deterministic weight from the covariance lower bound. -/
theorem weighted_integrable {f w : X → ℝ} (hw : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (h : AdmissibleTests.Admissible μ K f) (a : ℝ≥0∞) (ha : a ≠ 0)
    (hcov : ∀ y z, a * ENNReal.ofReal (w y) * ENNReal.ofReal (w z) ≤
      AdmissibleTests.covariance μ K y z) :
    Integrable (fun y ↦ w y * f y) μ := by
  refine ⟨(hw.mul h.1).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  have hle := weighted_mass_bound μ h.1 hw hw₀ a hcov
  by_contra! htop
  rw [top_le_iff.mp htop, pow_two, ENNReal.top_mul_top, ENNReal.mul_top ha] at hle
  exact h.2.not_ge hle

variable [MetricSpace X] [OpensMeasurableSpace X] [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (dh dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y, c * (t ^ (-dh/dw) *
    Real.exp (-(C*(dist x y ^ dw/t)^(1/(dw-1))))) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y, p t x y ≤ C * (t ^ (-dh/dw) *
    Real.exp (-(c*(dist x y ^ dw/t)^(1/(dw-1))))))

/-- The fixed polynomial weight in the global spatial trace of a heat integrand. -/
def traceWeight (exponent : ℝ) (o y : X) : ℝ := (1 + dist o y) ^ exponent

include k hdw hc hC hlower hupper in
omit [OpensMeasurableSpace X] in
/-- The source Riesz covariance dominates a product of global polynomial weights,
uniformly even as both spatial points go to infinity. -/
theorem covariance_product_lower (α : ℝ) (hα : 0 < α) (ha : 2 * α < dh / dw) (o : X) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ ∀ y z : X,
      a * ENNReal.ofReal (traceWeight (2 * α * dw - dh) o y) *
        ENNReal.ofReal (traceWeight (2 * α * dw - dh) o z) ≤
      AdmissibleTests.covariance μ (RieszKernel.kernel α p) y z := by
  obtain ⟨b, _, hb, _, hs⟩ := RieszKernel.two_sided p k.measurable dh dw (2*α) c C
    hdw (by positivity) ha hc hC hlower hupper
  refine ⟨ENNReal.ofReal b, (ENNReal.ofReal_pos.mpr hb).ne', ?_⟩
  have he : 2 * α * dw - dh ≤ 0 := by
    have h := (lt_div_iff₀ (by linarith : 0 < dw)).mp ha
    linarith
  intro y z
  rw [RieszConvolution.factor_covariance μ α hα p k.measurable k.nonneg k.symmetric k.chapman]
  by_cases hz : y = z
  · subst z
    rw [RieszDiagonal.kernel_eq_top p (2*α) (dh/dw) c (by positivity) hc y]
    · exact le_top
    · intro t ht
      have h := hlower t ht y y
      rw [dist_self, Real.zero_rpow (by linarith : dw ≠ 0), zero_div,
        Real.zero_rpow (div_ne_zero one_ne_zero (sub_ne_zero.mpr hdw.ne')),
        mul_zero, neg_zero, Real.exp_zero, mul_one] at h
      simpa only [neg_div] using h
  · have h₁ : 0 ≤ 1 + dist o y := by positivity
    have h₂ : 0 ≤ 1 + dist o z := by positivity
    have ht : dist y z ≤ (1 + dist o y) * (1 + dist o z) := by
      have htri := dist_triangle y o z
      rw [dist_comm y o] at htri
      nlinarith [mul_nonneg (dist_nonneg (x := o) (y := y)) (dist_nonneg (x := o) (y := z))]
    have hr := Real.rpow_le_rpow_of_nonpos (dist_pos.mpr hz) ht he
    rw [Real.mul_rpow h₁ h₂] at hr
    refine le_trans ?_ (hs y z hz).1
    rw [← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul (by unfold traceWeight; positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold traceWeight; nlinarith)

include hdw hc hC hlower hupper in
/-- At almost every time/sample pair, the fixed terminal integrand has a
finite global spatial absolute trace with polynomial weight. -/
theorem field_weighted_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [P.IsComplete] (α : ℝ) (hα : 0 < α) (ha : 2 * α < dh / dw)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p k.measurable) Ω P)
    (u : ColoredMildCompetitor.Field μ p k.measurable α D) (T : ℝ≥0) (x o : X) :
    ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
      Integrable (fun y ↦ traceWeight (2 * α * dw - dh) o y *
        ColoredMildCompetitor.integrand p u.value T x (q,y)) μ := by
  let w := traceWeight (2 * α * dw - dh) o
  have hw : Measurable w := by
    unfold w traceWeight
    exact ((continuous_const.add (continuous_const.dist continuous_id)).rpow_const
      (fun y ↦ Or.inl (by positivity : 1 + dist o y ≠ 0))).measurable
  have hn (y : X) : 0 ≤ w y := by unfold w traceWeight; positivity
  obtain ⟨a, ha₀, hac⟩ := covariance_product_lower μ p k dh dw c C hdw hc hC hlower hupper α hα ha o
  filter_upwards [u.admissible T x] with q hq
  exact weighted_integrable μ hw hn hq a ha₀ hac

end BCCK.ColoredWeightedSpatialTrace
