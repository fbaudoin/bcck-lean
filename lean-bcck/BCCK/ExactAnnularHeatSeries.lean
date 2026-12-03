module

public import BCCK.AnnularHeatTail

/-! # The literal unweakened first annular series in the source diffusion-tail proof -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ExactAnnularHeatSeries

/-- Exact source dyadic exponential rate 2^(nγ), γ=dw/(dw−1). -/
def dyadicFactor (dw : ℝ) (n : ℕ) : ℝ := 2 ^ ((n : ℝ) * (dw / (dw - 1)))

/-- Its literal real-power and iterated-power forms agree, including n=0. -/
theorem dyadicFactor_eq (dw : ℝ) (n : ℕ) :
    dyadicFactor dw n = ((2 : ℝ) ^ n) ^ (dw / (dw - 1)) := by
  rw [dyadicFactor, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- The exact original source annular kernel profile. -/
def profile (dh dw c C R s : ℝ) (n : ℕ) : ℝ :=
  C * s ^ (-(dh / dw)) * Real.exp (-c * dyadicFactor dw n * AnnularHeatTail.parameter dw R s)

/-- The scalar series even retains the SAME original c in its uniform exponential rate. -/
theorem uniform_same_rate (dh c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℝ, 1 ≤ ℓ →
      (∑' n : ℕ, DyadicExponentialTail.term dh c ℓ n) ≤ K * Real.exp (-c * ℓ) := by
  have hs := DyadicExponentialTail.summable dh c 1 hc zero_lt_one
  let S := ∑' n : ℕ, DyadicExponentialTail.term dh c 1 n
  have hS : 0 ≤ S := tsum_nonneg (fun n ↦ (DyadicExponentialTail.term_pos dh c 1 n).le)
  refine ⟨Real.exp c * (S + 1), mul_pos (Real.exp_pos _) (by linarith), ?_⟩
  intro ℓ hℓ
  have hb (n : ℕ) : DyadicExponentialTail.term dh c ℓ n ≤
      (Real.exp (-c * ℓ) * Real.exp c) * DyadicExponentialTail.term dh c 1 n := by
    have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hprod : 0 ≤ ((2 : ℝ) ^ n - 1) * (ℓ - 1) := mul_nonneg (by linarith) (by linarith)
    have he : -c * 2 ^ n * ℓ ≤ -c * ℓ + c + -c * 2 ^ n := by nlinarith
    calc
      _ ≤ ((2 : ℝ) ^ n) ^ dh * Real.exp (-c * ℓ + c + -c * 2 ^ n) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.rpow_nonneg (by positivity) _)
      _ = _ := by
        rw [Real.exp_add, Real.exp_add]
        dsimp [DyadicExponentialTail.term]
        simp only [mul_one]
        ring
  calc
    _ ≤ ∑' n : ℕ, (Real.exp (-c * ℓ) * Real.exp c) * DyadicExponentialTail.term dh c 1 n :=
      (DyadicExponentialTail.summable dh c ℓ hc (zero_lt_one.trans_le hℓ)).tsum_le_tsum
        hb (hs.mul_left _)
    _ = (Real.exp (-c * ℓ) * Real.exp c) * S := hs.tsum_mul_left _
    _ ≤ Real.exp c * (S + 1) * Real.exp (-c * ℓ) := by
      nlinarith [mul_pos (Real.exp_pos (-c * ℓ)) (Real.exp_pos c)]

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
/-- The actual original kernel obeys the unweakened 2^(nγ) exponential annular bound. -/
theorem kernel_bound (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R)
    (n : ℕ) (y : X) (hy : y ∈ MetricDyadicAnnuli.annulus x R n) :
    ‖p s x y‖ ≤ profile dh dw c C R s n := by
  have hdist := (MetricDyadicAnnuli.mem_annulus x y R n).mp hy
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n * R)
    (by simpa only [dist_comm] using hdist.1) (zero_lt_one.trans hdw).le
  have hprof := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n * R) ^ dw / s)
    (div_le_div_of_nonneg_right hp hs.le) (one_div_pos.mpr (sub_pos.mpr hdw)).le
  rw [AnnularHeatTail.dyadic_parameter dw R s hR hs n, ← dyadicFactor_eq dw n] at hprof
  rw [Real.norm_eq_abs, abs_of_nonneg (hn s hs x y)]
  apply (hu s hs x y).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.rpow_nonneg hs.le _))
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The exact first source summand retains the ORIGINAL outer-ball volume. -/
def summand (s : ℝ) (x : X) (R : ℝ) (n : ℕ) : ℝ :=
  profile dh dw c C R s n * μ.real (Metric.ball x ((2 : ℝ) ^ (n + 1) * R))

include hdw hc hC hv hn hu in
omit [OpensMeasurableSpace X] in
/-- Original annular integrals are controlled by the literal original-volume source summands. -/
theorem integral_le_summand (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ∫ y in MetricDyadicAnnuli.annulus x R n, p s x y ∂μ ≤ summand μ dh dw c C s x R n := by
  have hv' := hv x ((2 : ℝ) ^ (n + 1) * R) (by positivity)
  have hballfin : μ (Metric.ball x ((2 : ℝ) ^ (n + 1) * R)) ≠ ⊤ :=
    (hv'.trans_lt ENNReal.ofReal_lt_top).ne
  have hvol : μ (MetricDyadicAnnuli.annulus x R n) ≤
      μ (Metric.ball x ((2 : ℝ) ^ (n + 1) * R)) := measure_mono sdiff_subset
  have hfin : μ (MetricDyadicAnnuli.annulus x R n) < ⊤ := hvol.trans_lt
    (hv'.trans_lt ENNReal.ofReal_lt_top)
  have hle : (∫ y in MetricDyadicAnnuli.annulus x R n, p s x y ∂μ) ≤
      ‖∫ y in MetricDyadicAnnuli.annulus x R n, p s x y ∂μ‖ := by
    rw [Real.norm_eq_abs]
    exact le_abs_self _
  apply hle.trans ((norm_setIntegral_le_of_norm_le_const hfin
    (kernel_bound p dh dw c C hdw hc hC hn hu s hs x R hR n)).trans ?_)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hballfin hvol) (by
    dsimp [profile]
    positivity)

include hdw hA hc hC hv in
omit [OpensMeasurableSpace X] in
/-- Ahlfors upper volume and γ≥1 give the normalized second source series term by term. -/
theorem summand_le (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    summand μ dh dw c C s x R n ≤
      (A * C * 2 ^ dh) * (R ^ dh * s ^ (-(dh / dw))) *
        DyadicExponentialTail.term dh c (AnnularHeatTail.parameter dw R s) n := by
  have hv' := hv x ((2 : ℝ) ^ (n + 1) * R) (by positivity)
  have hvol : μ.real (Metric.ball x ((2 : ℝ) ^ (n + 1) * R)) ≤
      A * ((2 : ℝ) ^ (n + 1) * R) ^ dh :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv').trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hrate := AnnularHeatTail.dyadic_parameter_lower dw R s hdw hR hs n
  rw [AnnularHeatTail.dyadic_parameter dw R s hR hs n, ← dyadicFactor_eq dw n] at hrate
  have hp : profile dh dw c C R s n ≤ C * s ^ (-(dh / dw)) *
      Real.exp (-c * 2 ^ n * AnnularHeatTail.parameter dw R s) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.rpow_nonneg hs.le _))
    apply Real.exp_le_exp.mpr
    nlinarith
  apply (mul_le_mul hp hvol measureReal_nonneg (by positivity)).trans_eq
  rw [DyadicExponentialTail.term, pow_succ,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n * 2) hR.le,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n) (by norm_num)]
  ring

include hdw hA hc hC hv in
omit [OpensMeasurableSpace X] in
/-- The literal original-volume annular series is actually summable. -/
theorem summable (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R) :
    Summable (summand μ dh dw c C s x R) := by
  apply Summable.of_nonneg_of_le (fun n ↦ by dsimp [summand, profile]; positivity)
    (summand_le μ dh dw A c C hdw hA hc hC hv s hs x R hR)
  exact (DyadicExponentialTail.summable dh c (AnnularHeatTail.parameter dw R s) hc
    (AnnularHeatTail.parameter_pos dw R s hR hs)).mul_left _

include hdw hA hc hC hv hn hu hmass in
/-- The FIRST source displayed annular sum, with unweakened γ and original ball volumes. -/
theorem tail_le_source_series (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R) :
    HeatTailDilation.tail p μ s x R ≤ ∑' n : ℕ, summand μ dh dw c C s x R n := by
  have hi := HeatTailDilation.row_integrable p μ hmass s hs x
  rw [HeatTailDilation.tail, MetricDyadicAnnuli.integral_sum μ _ hi x R hR]
  exact (MetricDyadicAnnuli.summable_integrals μ _ hi x R hR.le).tsum_le_tsum
    (integral_le_summand μ p dh dw A c C hdw hc hC hv hn hu s hs x R hR)
    (summable μ dh dw A c C hdw hA hc hC hv s hs x R hR)

include hdw hA hc hC hv in
omit [OpensMeasurableSpace X] in
/-- The SECOND source inequality, derived from the literal original-volume first series. -/
theorem source_series_le (s : ℝ) (hs : 0 < s) (x : X) (R : ℝ) (hR : 0 < R) :
    (∑' n : ℕ, summand μ dh dw c C s x R n) ≤
      (A * C * 2 ^ dh) * (R ^ dh * s ^ (-(dh / dw))) *
        ∑' n : ℕ, DyadicExponentialTail.term dh c (AnnularHeatTail.parameter dw R s) n := by
  have hs' := DyadicExponentialTail.summable dh c (AnnularHeatTail.parameter dw R s) hc
    (AnnularHeatTail.parameter_pos dw R s hR hs)
  calc
    _ ≤ ∑' n : ℕ, (A * C * 2 ^ dh) * (R ^ dh * s ^ (-(dh / dw))) *
        DyadicExponentialTail.term dh c (AnnularHeatTail.parameter dw R s) n :=
      (summable μ dh dw A c C hdw hA hc hC hv s hs x R hR).tsum_le_tsum
        (summand_le μ dh dw A c C hdw hA hc hC hv s hs x R hR) (hs'.mul_left _)
    _ = _ := hs'.tsum_mul_left _

include hdw hA hc hC hv hn hu hmass in
/-- The first exact annular inequality holds on the actual original diffusion starting laws. -/
theorem probability_le_source_series {Ω : Type*} [MeasurableSpace Ω]
    (d : SourceHeatKernelProperties.TransitionData μ p Ω) (s : ℝ≥0) (hs : 0 < s)
    (x : X) (R : ℝ) (hR : 0 < R) :
    (d.law x).real {ω | R ≤ dist (d.path s ω) x} ≤
      ∑' n : ℕ, summand μ dh dw c C s x R n := by
  rw [DiffusionTailBound.probability_eq_tail μ p d s hs x R]
  exact tail_le_source_series μ p dh dw A c C hdw hA hc hC hv hn hu hmass s hs x R hR

end BCCK.ExactAnnularHeatSeries
