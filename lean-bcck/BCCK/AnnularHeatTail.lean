module

public import BCCK.MetricDyadicAnnuli
public import BCCK.DyadicExponentialTail
public import BCCK.DiffusionTailBound

/-! # The actual continuum annular proof of the original heat displacement tail

Only the upper heat profile, original ball-volume bound and row mass are used.
The lower heat bound is not a premise of this annular construction.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.AnnularHeatTail

/-- The literal source dimensionless off-diagonal parameter. -/
def parameter (dw R s : ℝ) : ℝ := (R ^ dw / s) ^ (1 / (dw - 1))

/-- Positive radii and times make the actual source parameter positive. -/
theorem parameter_pos (dw R s : ℝ) (hR : 0 < R) (hs : 0 < s) : 0 < parameter dw R s :=
  Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hR _) hs) _

/-- The source threshold implies the literal parameter is at least one. -/
theorem one_le_parameter (dw R s : ℝ) (hdw : 1 < dw) (hs : 0 < s)
    (hR : s ^ (1 / dw) ≤ R) : 1 ≤ parameter dw R s := by
  have hdw0 : 0 < dw := zero_lt_one.trans hdw
  have hR0 : 0 < R := (Real.rpow_pos_of_pos hs _).trans_le hR
  have hp : s ≤ R ^ dw := by
    have hh := Real.rpow_le_rpow (Real.rpow_pos_of_pos hs (1 / dw)).le hR hdw0.le
    rw [← Real.rpow_mul hs.le, one_div_mul_cancel hdw0.ne', Real.rpow_one] at hh
    exact hh
  exact Real.one_le_rpow ((one_le_div hs).mpr hp) (one_div_pos.mpr (sub_pos.mpr hdw)).le

/-- Exact dyadic scaling before the exponential weakening in the source annular proof. -/
theorem dyadic_parameter (dw R s : ℝ) (hR : 0 < R) (hs : 0 < s) (n : ℕ) :
    (((2 : ℝ) ^ n * R) ^ dw / s) ^ (1 / (dw - 1)) =
      ((2 : ℝ) ^ n) ^ (dw / (dw - 1)) * parameter dw R s := by
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n) hR.le, mul_div_assoc,
    Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  congr 2
  ring

/-- The dyadic rate exponent exceeds one, so its exponential dominates the coarser source series. -/
theorem dyadic_parameter_lower (dw R s : ℝ) (hdw : 1 < dw) (hR : 0 < R) (hs : 0 < s)
    (n : ℕ) :
    (2 : ℝ) ^ n * parameter dw R s ≤
      (((2 : ℝ) ^ n * R) ^ dw / s) ^ (1 / (dw - 1)) := by
  rw [dyadic_parameter dw R s hR hs n]
  apply mul_le_mul_of_nonneg_right _ (parameter_pos dw R s hR hs).le
  have hγ : 1 ≤ dw / (dw - 1) := (le_div_iff₀ (sub_pos.mpr hdw)).mpr (by linarith)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hγ

/-- The polynomial radial prefactor is exactly the source parameter's stated real power. -/
theorem parameter_power (dh dw R s : ℝ) (hdw : 1 < dw) (hR : 0 < R) (hs : 0 < s) :
    R ^ dh * s ^ (-(dh / dw)) = parameter dw R s ^ (dh * (dw - 1) / dw) := by
  have hdw0 : 0 < dw := zero_lt_one.trans hdw
  rw [parameter, ← Real.rpow_mul (by positivity : 0 ≤ R ^ dw / s)]
  rw [show 1 / (dw - 1) * (dh * (dw - 1) / dw) = dh / dw by
    field_simp [(sub_pos.mpr hdw).ne', hdw0.ne']]
  rw [Real.div_rpow (Real.rpow_nonneg hR.le _) hs.le, ← Real.rpow_mul hR.le,
    show dw * (dh / dw) = dh by field_simp, div_eq_mul_inv, Real.rpow_neg hs.le]
  ring

/-- The source radial polynomial prefactor equals the exact unscaled radius/time powers. -/
theorem ratio_power (dh dw R s : ℝ) (hdw : 1 < dw) (hR : 0 < R) (hs : 0 < s) :
    (R ^ dw / s) ^ (dh / dw) = R ^ dh * s ^ (-(dh / dw)) := by
  rw [Real.div_rpow (Real.rpow_nonneg hR.le _) hs.le, ← Real.rpow_mul hR.le,
    show dw * (dh / dw) = dh by field_simp [(zero_lt_one.trans hdw).ne'],
    Real.rpow_neg hs.le]
  ring

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (dh dw A c C : ℝ) (hdw : 1 < dw) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C)
  (hv : ∀ x : X, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ dh))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-(dh / dw)) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)

include hdw hc hC hn hu in
omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The actual upper heat bound gives the coarser exponential estimate on each original annulus. -/
theorem kernel_on_annulus (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R)
    (n : ℕ) (y : X) (hy : y ∈ MetricDyadicAnnuli.annulus x R n) :
    ‖p s x y‖ ≤ C * s ^ (-(dh / dw)) *
      Real.exp (-c * 2 ^ n * parameter dw R s) := by
  have hdist := (MetricDyadicAnnuli.mem_annulus x y R n).mp hy
  have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n * R)
    (by simpa only [dist_comm] using hdist.1) (zero_lt_one.trans hdw).le
  have hprof := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n * R) ^ dw / s)
    (div_le_div_of_nonneg_right hpow hs.le) (one_div_pos.mpr (sub_pos.mpr hdw)).le
  have hcoarse := (dyadic_parameter_lower dw R s hdw hR hs n).trans hprof
  rw [Real.norm_eq_abs, abs_of_nonneg (hn s hs x y)]
  apply (hu s hs x y).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.rpow_nonneg hs.le _))
  apply Real.exp_le_exp.mpr
  nlinarith

include hdw hA hc hC hv hn hu in
omit [OpensMeasurableSpace X] in
/-- Genuine Ahlfors upper volume converts every original annular integral to its scalar term. -/
theorem annular_integral_le (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ∫ y in MetricDyadicAnnuli.annulus x R n, p s x y ∂μ ≤
      (A * C * 2 ^ dh) * (R ^ dh * s ^ (-(dh / dw))) *
        DyadicExponentialTail.term dh c (parameter dw R s) n := by
  have hb := MetricDyadicAnnuli.integral_le_volume μ dh A hA.le hv (p s x)
    (C * s ^ (-(dh / dw)) * Real.exp (-c * 2 ^ n * parameter dw R s))
    (by positivity) x R hR n (kernel_on_annulus p dh dw c C hdw hc hC hn hu s hs x R hR n)
  apply hb.trans_eq
  rw [DyadicExponentialTail.term, pow_succ,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n * 2) hR.le,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n) (by norm_num)]
  ring

include hdw hA hc hC hv hn hu hmass in
/-- The source's actual one-time tail is bounded by the literal annular scalar series. -/
theorem tail_le_series (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R) :
    HeatTailDilation.tail p μ s x R ≤
      (A * C * 2 ^ dh) * (R ^ dh * s ^ (-(dh / dw))) *
        ∑' n : ℕ, DyadicExponentialTail.term dh c (parameter dw R s) n := by
  have hi := HeatTailDilation.row_integrable p μ hmass s hs x
  have hsum := DyadicExponentialTail.summable dh c (parameter dw R s) hc
    (parameter_pos dw R s hR hs)
  rw [HeatTailDilation.tail, MetricDyadicAnnuli.integral_sum μ _ hi x R hR]
  calc
    _ ≤ ∑' n : ℕ, (A * C * 2 ^ dh) * (R ^ dh * s ^ (-(dh / dw))) *
        DyadicExponentialTail.term dh c (parameter dw R s) n :=
      (MetricDyadicAnnuli.summable_integrals μ _ hi x R hR.le).tsum_le_tsum
        (annular_integral_le μ p dh dw A c C hdw hA hc hC hv hn hu s hs x R hR)
        (hsum.mul_left _)
    _ = _ := hsum.tsum_mul_left _

include hdw hA hc hC hv hn hu hmass in
/-- The full upper-only/Ahlfors annular proof gives uniform structural displacement constants. -/
theorem uniform_bound : ∃ K : ℝ, 0 < K ∧ ∀ s > 0, ∀ x : X, ∀ R : ℝ,
    s ^ (1 / dw) ≤ R → HeatTailDilation.tail p μ s x R ≤
      K * Real.exp (-(c / 4) * parameter dw R s) := by
  obtain ⟨K, hK, hb⟩ := DyadicExponentialTail.uniform_polynomial_bound
    dh (dh * (dw - 1) / dw) c hc
  refine ⟨A * C * 2 ^ dh * K, by positivity, ?_⟩
  intro s hs x R hR
  have hR0 : 0 < R := (Real.rpow_pos_of_pos hs _).trans_le hR
  have htail := tail_le_series μ p dh dw A c C hdw hA hc hC hv hn hu hmass s hs x R hR0
  rw [parameter_power dh dw R s hdw hR0 hs] at htail
  have hh := mul_le_mul_of_nonneg_left (hb (parameter dw R s) (one_le_parameter dw R s hdw hs hR))
    (show 0 ≤ A * C * 2 ^ dh by positivity)
  exact htail.trans (by simpa only [mul_assoc] using hh)

end BCCK.AnnularHeatTail

namespace BCCK.SourceAnnularDiffusionTail

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace Ω] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)
  (dh dw A c C : ℝ) (hdw : 1 < dw) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C)
  (hv : ∀ x : X, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ dh))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-(dh / dw)) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

include d hdw hA hc hC hv hn hu in
/-- The genuine upper-only/Ahlfors annular proof on the original given diffusion starting laws. -/
theorem bound : ∃ K : ℝ, 0 < K ∧ ∀ z : X, ∀ s > 0, ∀ R : ℝ,
    s ^ (1 / dw) ≤ R →
      (d.law z).real {ω | R ≤ dist (d.path s.toNNReal ω) z} ≤
        K * Real.exp (-(c / 4) * AnnularHeatTail.parameter dw R s) := by
  have hmass : ∀ s > 0, ∀ x, ∫ y, p s x y ∂μ = 1 := by
    intro s hs x
    have := d.probability x
    have hm := HeatTransitionExpectation.row_mass μ (d.law x) (d.path s.toNNReal)
      (p (s.toNNReal : ℝ)) x (d.density s.toNNReal (Real.toNNReal_pos.mpr hs) x)
    simpa only [Real.coe_toNNReal s hs.le] using hm
  obtain ⟨K, hK, hb⟩ := AnnularHeatTail.uniform_bound μ p dh dw A c C hdw hA hc hC hv hn hu hmass
  refine ⟨K, hK, ?_⟩
  intro z s hs R hR
  have he : (d.law z).real {ω | R ≤ dist (d.path s.toNNReal ω) z} =
      HeatTailDilation.tail p μ s z R := by
    simpa only [Real.coe_toNNReal s hs.le] using DiffusionTailBound.probability_eq_tail μ p d
      s.toNNReal (Real.toNNReal_pos.mpr hs) z R
  exact he.le.trans (hb s hs z R hR)

end BCCK.SourceAnnularDiffusionTail
