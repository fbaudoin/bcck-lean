module

public import PAM.StochasticConvolutionPairing
public import PAM.HilbertSeriesPairing
public import PAM.DominatedSpatialSeries
public import PAM.HeatAbsoluteCovariance

/-!
# Signed stochastic convolution energy and its absolute-covariance majorant

The signed identity is obtained from the actual component Itô pairings and
unconditional L² sums. Absolute integrability is proved before spatial/time
exchange. The original absolute covariance is used solely for an upper bound.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000
namespace PAM.StochasticConvolutionEnergy

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy--Schwarz with a common squared-norm bound. -/
theorem abs_inner_le (a b : E) (B : ℝ) (hB : 0 ≤ B)
    (ha : ‖a‖ ^ 2 ≤ B) (hb : ‖b‖ ^ 2 ≤ B) : |inner ℝ a b| ≤ B := by
  rw [← Real.norm_eq_abs]
  apply (norm_inner_le_norm a b).trans
  have h := mul_le_mul (Real.le_sqrt_of_sq_le ha) (Real.le_sqrt_of_sq_le hb)
    (norm_nonneg _) (Real.sqrt_nonneg B)
  simpa only [← pow_two, Real.sq_sqrt hB] using h
end Hilbert

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

include G in
omit [μ.IsComplete] in
/-- The finite diagonal controls absolute entries, by the actual spatial Hilbert pairing. -/
theorem abs_covariance_le (L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (y z : V) : |N.covariance y z| ≤ L := by
  rw [← CoordinateNoiseIntegral.inner_vector_vector G N y z]
  exact abs_inner_le (CoordinateNoiseIntegral.vector G N y)
    (CoordinateNoiseIntegral.vector G N z) L hL
    (by rw [CoordinateNoiseIntegral.norm_vector_sq G N y]; exact hd y)
    (by rw [CoordinateNoiseIntegral.norm_vector_sq G N z]; exact hd z)

/-- Scalar section pairings equal the integrals of the original representatives. -/
theorem inner_section (u : MildSolution.Field N) (s : ℝ≥0) (y z : V) :
    inner ℝ (u.sectionLp s y) (u.sectionLp s z) =
      ∫ ω, u.value s y ω * u.value s z ω ∂μ := by
  rw [L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [u.sectionLp_ae_eq s y, u.sectionLp_ae_eq s z] with ω hy hz
  rw [hy, hz]

/-- Scalar pairings are measurable in time without Hilbert-valued separability. -/
theorem measurable_inner_section (u : MildSolution.Field N) (y z : V) :
    Measurable (fun s ↦ inner ℝ (u.sectionLp s y) (u.sectionLp s z)) := by
  have := N.gaussian.isProbabilityMeasure
  have hy := (u.predictable y).mono (PredictableHilbertLp.predictable_le _)
  have hz := (u.predictable z).mono (PredictableHilbertLp.predictable_le _)
  have hi := StronglyMeasurable.integral_prod_right (ν := μ)
    (f := fun s ω ↦ u.value s y ω * u.value s z ω) (hy.mul hz)
  simpa only [inner_section] using hi.measurable

/-- The original signed integrand in the largest-time covariance recursion. -/
def signed (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x : V)
    (p : V × V) (s : ℝ≥0) : ℝ :=
  β ^ 2 * G.heatTransitionKernel ((t : ℝ) - s) x p.1 *
    G.heatTransitionKernel ((t : ℝ) - s) x p.2 * N.covariance p.1 p.2 *
      inner ℝ (u.sectionLp s p.1) (u.sectionLp s p.2)

/-- Every signed spatial integrand is measurable in time. -/
theorem measurable_signed (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0)
    (x : V) (p : V × V) : Measurable (signed G N u β t x p) := by
  have hc (y : V) : Continuous (fun s : ℝ≥0 ↦
      G.heatTransitionKernel ((t : ℝ) - s) x y) :=
    (G.continuous_heatTransitionKernel x y).comp (continuous_const.sub NNReal.continuous_coe)
  exact (((measurable_const.mul (hc p.1).measurable).mul (hc p.2).measurable).mul_const _)
    |>.mul (measurable_inner_section N u p.1 p.2)

/-- One fixed graph row dominates all absolute spatial/time terms on the horizon. -/
theorem norm_signed_le (u : MildSolution.Field N) (β L M : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (t : ℝ≥0) (x : V) (hM : 0 ≤ M)
    (hb : ∀ s ≤ t, ∀ y, ‖u.sectionLp s y‖ ^ 2 ≤ M)
    (p : V × V) (s : ℝ≥0) (hs : s ∈ Ioc 0 t) :
    ‖signed G N u β t x p s‖ ≤ HeatAbsoluteCovariance.pairWeight G t x p *
      (β ^ 2 * Real.exp t ^ 2 * L * M) := by
  have hr : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2
  rw [signed, norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg β),
    Real.norm_of_nonneg (G.heatTransitionKernel_nonneg _ hr x p.1),
    Real.norm_of_nonneg (G.heatTransitionKernel_nonneg _ hr x p.2)]
  calc
    _ ≤ β ^ 2 * (Real.exp t * G.heatTransitionKernel t x p.1) *
        (Real.exp t * G.heatTransitionKernel t x p.2) * L * M := by
      have hn (y : V) := G.heatTransitionKernel_nonneg _ hr x y
      have hT (y : V) : 0 ≤ Real.exp t * G.heatTransitionKernel t x y :=
        mul_nonneg (Real.exp_pos _).le (G.heatTransitionKernel_nonneg t t.coe_nonneg x y)
      have hc := abs_covariance_le G N L hL hd p.1 p.2
      have hm := abs_inner_le _ _ M hM (hb s hs.2 p.1) (hb s hs.2 p.2)
      rw [← Real.norm_eq_abs] at hc hm
      have hb' (y : V) := PicardLiteralBounds.transition_le_static G t _ hr
        (sub_le_self _ s.coe_nonneg) x y
      have hp := mul_le_mul
        (mul_le_mul_of_nonneg_left (hb' p.1) (sq_nonneg β)) (hb' p.2)
        (hn p.2) (mul_nonneg (sq_nonneg β) (hT p.1))
      exact mul_le_mul (mul_le_mul hp hc (norm_nonneg _)
        (mul_nonneg (mul_nonneg (sq_nonneg β) (hT p.1)) (hT p.2))) hm
          (norm_nonneg _) (mul_nonneg
            (mul_nonneg (mul_nonneg (sq_nonneg β) (hT p.1)) (hT p.2)) hL)
    _ = _ := by unfold HeatAbsoluteCovariance.pairWeight; ring

/-- Absolute signed spatial energy is integrable before the infinite exchange. -/
theorem integrable_sum_abs (u : MildSolution.Field N) (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (t : ℝ≥0) (x : V) :
    IntegrableOn (fun s ↦ ∑' p, ‖signed G N u β t x p s‖) (Ioc 0 t)
      HilbertStepEnergy.timeMeasure := by
  obtain ⟨M, hM, hb⟩ := u.momentBound t
  have hb' : ∀ s ≤ t, ∀ y, ‖u.sectionLp s y‖ ^ 2 ≤ M := by
    intro s hs y
    rw [u.norm_sectionLp_sq]
    exact hb s hs y
  let F := fun p ↦ (Ioc 0 t).indicator (signed G N u β t x p)
  have bound (p : V × V) (s : ℝ≥0) : ‖F p s‖ ≤
      HeatAbsoluteCovariance.pairWeight G t x p *
        (Ioc 0 t).indicator (fun _ ↦ β ^ 2 * Real.exp t ^ 2 * L * M) s := by
    classical
    by_cases hs : s ∈ Ioc 0 t
    · simpa only [F, indicator_of_mem hs] using norm_signed_le G N u β L M hL hd t x hM hb' p s hs
    · simp only [F, indicator_of_notMem hs, norm_zero, mul_zero, le_refl]
  have hi : Integrable ((Ioc 0 t).indicator (fun _ : ℝ≥0 ↦ β ^ 2 * Real.exp t ^ 2 * L * M))
      HilbertStepEnergy.timeMeasure :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by
      rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
  have h := DominatedSpatialSeries.integrable_sum_norm F _ _
    (HeatAbsoluteCovariance.summable_pairWeight G t x)
    (fun p ↦ ((measurable_signed G N u β t x p).stronglyMeasurable.indicator
      measurableSet_Ioc).aestronglyMeasurable) hi bound
  exact h.integrableOn.congr (ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs ↦ by
    apply tsum_congr
    intro p
    simp only [F, indicator_of_mem hs]))

/-- The same domination gives the actual signed spatial/time exchange. -/
theorem integral_sum_eq (u : MildSolution.Field N) (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (t : ℝ≥0) (x : V) :
    (∫ s in Ioc 0 t, ∑' p, signed G N u β t x p s ∂HilbertStepEnergy.timeMeasure) =
      ∑' p, ∫ s in Ioc 0 t, signed G N u β t x p s ∂HilbertStepEnergy.timeMeasure := by
  obtain ⟨M, hM, hb⟩ := u.momentBound t
  have hb' : ∀ s ≤ t, ∀ y, ‖u.sectionLp s y‖ ^ 2 ≤ M := by
    intro s hs y
    rw [u.norm_sectionLp_sq]
    exact hb s hs y
  let F := fun p ↦ (Ioc 0 t).indicator (signed G N u β t x p)
  have hi : Integrable ((Ioc 0 t).indicator (fun _ : ℝ≥0 ↦ β ^ 2 * Real.exp t ^ 2 * L * M))
      HilbertStepEnergy.timeMeasure :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by
      rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
  have h := DominatedSpatialSeries.integral_sum F _ _
    (HeatAbsoluteCovariance.summable_pairWeight G t x)
    (fun p ↦ ((measurable_signed G N u β t x p).stronglyMeasurable.indicator
      measurableSet_Ioc).aestronglyMeasurable) hi (fun p s ↦ by
        classical
        by_cases hs : s ∈ Ioc 0 t
        · simpa only [F, indicator_of_mem hs] using
            norm_signed_le G N u β L M hL hd t x hM hb' p s hs
        · simp only [F, indicator_of_notMem hs, norm_zero, mul_zero, le_refl])
  simp only [F, integral_indicator measurableSet_Ioc] at h
  rw [← h, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext s
  classical
  by_cases hs : s ∈ Ioc 0 t
  · simp only [indicator_of_mem hs]
  · simp only [indicator_of_notMem hs, tsum_zero]

/-- The actual unconditional convolution energy has the integrated signed covariance recursion. -/
theorem norm_convolution_sq_eq (u : MildSolution.Field N) (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (t : ℝ≥0) (x : V) :
    ‖BoundedStochasticConvolution.convolution G N u β t x‖ ^ 2 =
      ∫ s in Ioc 0 t, ∑' p, signed G N u β t x p s ∂HilbertStepEnergy.timeMeasure := by
  rw [← real_inner_self_eq_norm_sq, BoundedStochasticConvolution.convolution,
    HilbertSeriesPairing.inner_tsum_tsum _ _
      (BoundedStochasticConvolution.summable_norm_component G N u β t x L hL hd)
      (BoundedStochasticConvolution.summable_norm_component G N u β t x L hL hd),
    integral_sum_eq G N u β L hL hd t x]
  apply tsum_congr
  intro p
  rw [BoundedStochasticConvolution.inner_component, min_self]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun s ↦ by unfold signed; ring)

/-- Pointwise Cauchy--Schwarz gives the original absolute-covariance row majorant. -/
theorem sum_le_kernel (u : MildSolution.Field N) (β L B : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (t s : ℝ≥0) (hs : s ≤ t) (x : V) (hB : 0 ≤ B)
    (hb : ∀ y, ‖u.sectionLp s y‖ ^ 2 ≤ B) :
    (∑' p, signed G N u β t x p s) ≤
      β ^ 2 * HeatAbsoluteCovariance.kernel G N.covariance ((t : ℝ) - s) * B := by
  let r : ℝ≥0 := ⟨(t : ℝ) - s, sub_nonneg.mpr hs⟩
  have hc := abs_covariance_le G N L hL hd
  have hn (p : V × V) : ‖signed G N u β t x p s‖ ≤
      HeatAbsoluteCovariance.pairWeight G r x p * |N.covariance p.1 p.2| * (β ^ 2 * B) := by
    rw [signed, norm_mul, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (sq_nonneg β),
      Real.norm_of_nonneg (G.heatTransitionKernel_nonneg _
        (sub_nonneg.mpr (show (s : ℝ) ≤ t from hs)) x p.1),
      Real.norm_of_nonneg (G.heatTransitionKernel_nonneg _
        (sub_nonneg.mpr (show (s : ℝ) ≤ t from hs)) x p.2)]
    calc
      _ ≤ β ^ 2 * G.heatTransitionKernel r x p.1 * G.heatTransitionKernel r x p.2 *
          ‖N.covariance p.1 p.2‖ * B := by
        apply mul_le_mul_of_nonneg_left
          (show ‖inner ℝ (u.sectionLp s p.1) (u.sectionLp s p.2)‖ ≤ B by
            simpa only [Real.norm_eq_abs] using abs_inner_le _ _ B hB (hb p.1) (hb p.2))
        exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg β)
          (G.heatTransitionKernel_nonneg r r.coe_nonneg x p.1))
          (G.heatTransitionKernel_nonneg r r.coe_nonneg x p.2)) (norm_nonneg _)
      _ = _ := by unfold HeatAbsoluteCovariance.pairWeight; rw [Real.norm_eq_abs]; ring
  have hsum := (HeatAbsoluteCovariance.summable_row G N.covariance L hc r x).mul_right (β ^ 2 * B)
  calc
    _ ≤ ∑' p, HeatAbsoluteCovariance.pairWeight G r x p * |N.covariance p.1 p.2| *
        (β ^ 2 * B) :=
      (hsum.of_norm_bounded hn).tsum_le_tsum (fun p ↦ (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hn p)) hsum
    _ = β ^ 2 * HeatAbsoluteCovariance.row G N.covariance r x * B := by
      rw [tsum_mul_right]; unfold HeatAbsoluteCovariance.row; ring
    _ ≤ β ^ 2 * HeatAbsoluteCovariance.kernel G N.covariance r * B := by
      gcongr
      exact HeatAbsoluteCovariance.row_le_kernel G N.covariance L hc r x

/-- The absolute-covariance convolution inequality for every measurable integrable
time majorant of the actual field energies. -/
theorem norm_convolution_sq_le (u : MildSolution.Field N) (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (t : ℝ≥0) (x : V) (B : ℝ≥0 → ℝ)
    (hB : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hi : IntegrableOn (fun s : ℝ≥0 ↦ HeatAbsoluteCovariance.kernel G N.covariance
      ((t : ℝ) - s) * B s) (Ioc 0 t) HilbertStepEnergy.timeMeasure)
    (hb : ∀ s ∈ Ioc 0 t, ∀ y, ‖u.sectionLp s y‖ ^ 2 ≤ B s) :
    ‖BoundedStochasticConvolution.convolution G N u β t x‖ ^ 2 ≤
      β ^ 2 * ∫ s : ℝ≥0 in Ioc 0 t, HeatAbsoluteCovariance.kernel G N.covariance
        ((t : ℝ) - s) * B s ∂HilbertStepEnergy.timeMeasure := by
  rw [norm_convolution_sq_eq G N u β L hL hd t x, ← integral_const_mul]
  have habs := integrable_sum_abs G N u β L hL hd t x
  have hm : AEStronglyMeasurable (fun s ↦ ∑' p, signed G N u β t x p s)
      (HilbertStepEnergy.timeMeasure.restrict (Ioc 0 t)) := by
    obtain ⟨M, hM, hbM⟩ := u.momentBound t
    let S := Function.support (HeatAbsoluteCovariance.pairWeight G t x)
    have : Countable S :=
      (HeatAbsoluteCovariance.summable_pairWeight G t x).countable_support.to_subtype
    have he (s : ℝ≥0) (hs : s ∈ Ioc 0 t) :
        (∑' p : S, signed G N u β t x p s) = ∑' p, signed G N u β t x p s := by
      apply tsum_subtype_eq_of_support_subset (s := S) (f := fun p ↦ signed G N u β t x p s)
      intro p hp
      by_contra hn
      apply hp
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      have h := norm_signed_le G N u β L M hL hd t x hM
        (fun r hr y ↦ (u.norm_sectionLp_sq r y).trans_le (hbM r hr y)) p s hs
      simpa only [show HeatAbsoluteCovariance.pairWeight G t x p = 0 from not_ne_iff.mp hn,
        zero_mul] using h
    exact (AEStronglyMeasurable.tsum (L := SummationFilter.unconditional S)
      (fun p : S ↦ (measurable_signed G N u β t x p).aestronglyMeasurable)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc he)
  have hsig : IntegrableOn (fun s ↦ ∑' p, signed G N u β t x p s) (Ioc 0 t)
      HilbertStepEnergy.timeMeasure := habs.mono' hm
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs ↦ norm_tsum_le_tsum_norm
          (by
            obtain ⟨M, hM, hbM⟩ := u.momentBound t
            exact (HeatAbsoluteCovariance.summable_pairWeight G t x).mul_right
              (β ^ 2 * Real.exp t ^ 2 * L * M) |>.of_nonneg_of_le
                (fun _ ↦ norm_nonneg _) (fun p ↦
                  norm_signed_le G N u β L M hL hd t x hM
                    (fun r hr y ↦ (u.norm_sectionLp_sq r y).trans_le (hbM r hr y)) p s hs))))
  apply setIntegral_mono_on hsig (hi.const_mul _) measurableSet_Ioc
  intro s hs
  simpa only [mul_assoc] using sum_le_kernel G N u β L (B s) hL hd t s hs.2 x (hB s hs) (hb s hs)

end PAM.StochasticConvolutionEnergy
