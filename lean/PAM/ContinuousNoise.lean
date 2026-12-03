module

public import PAM.IntrinsicSimpleIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PAM.DyadicPathExtension

/-!
# Gaussian noise moment bounds for continuous modifications

The actual centered Gaussian fourth moment supplies summable dyadic increment
bounds without an assumption on the covariance diagonal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

noncomputable section

namespace PAM.ContinuousNoise

/-- The fourth centered real Gaussian moment, including zero variance. -/
theorem integral_pow_four_gaussianReal (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (v * t ^ 2 / 2)
  let f₁ : ℝ → ℝ := fun t ↦ (v * t) * f t
  let f₂ : ℝ → ℝ := fun t ↦ ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) * f t
  let f₃ : ℝ → ℝ := fun t ↦ (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) * f t
  have hd t : HasDerivAt f ((v : ℝ) * t * f t) t := by
    convert (((((hasDerivAt_id t).pow 2).const_mul (v : ℝ)).div_const 2).exp) using 1 <;>
      dsimp [f]; ring
  have h₁ : deriv f = f₁ := by
    funext t
    exact (hd t).deriv
  have h₂ : deriv f₁ = f₂ := by
    funext t
    change deriv ((fun y : ℝ ↦ (v : ℝ) * y) * f) t = _
    convert ((((hasDerivAt_id t).const_mul (v : ℝ)).mul (hd t)).deriv) using 1 <;>
      dsimp [f₂]; ring
  have h₃ : deriv f₂ = f₃ := by
    funext t
    change deriv (((fun _ : ℝ ↦ (v : ℝ)) +
      (fun y : ℝ ↦ (v : ℝ) ^ 2 * y ^ 2)) * f) t = _
    convert (((hasDerivAt_const t (v : ℝ)).add
      (((hasDerivAt_id t).pow 2).const_mul ((v : ℝ) ^ 2))).mul (hd t)).deriv using 1 <;>
      dsimp [f₃]; ring
  have h₄ : deriv f₃ 0 = 3 * (v : ℝ) ^ 2 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (3 * (v : ℝ) ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul ((v : ℝ) ^ 3))).mul (hd 0)).deriv
    change deriv (((fun y : ℝ ↦ 3 * (v : ℝ) ^ 2 * y) +
      (fun y : ℝ ↦ (v : ℝ) ^ 3 * y ^ 3)) * f) 0 = _
    simpa [f] using h
  have hmgf : iteratedDeriv 4 (mgf id (gaussianReal 0 v)) 0 =
      ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v := by
    simpa only [Pi.pow_apply, id_eq] using
      iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) 4
  rw [← hmgf]
  change iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 v)) 0 = _
  rw [mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  change iteratedDeriv 4 f 0 = _
  rw [iteratedDeriv_succ' (n := 3), h₁, iteratedDeriv_succ' (n := 2), h₂,
    iteratedDeriv_succ' (n := 1), h₃, iteratedDeriv_one]
  exact h₄

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The fourth moment of any centered real Gaussian is three times squared variance. -/
theorem integral_pow_four_of_hasGaussianLaw {X : Ω → ℝ} (hX : HasGaussianLaw X μ)
    (hcenter : (∫ ω, X ω ∂μ) = 0) :
    (∫ ω, X ω ^ 4 ∂μ) = 3 * Var[X; μ] ^ 2 := by
  calc
    _ = ∫ x : ℝ, x ^ 4 ∂μ.map X := (integral_map hX.aemeasurable (by fun_prop)).symm
    _ = 3 * ((Var[X; μ]).toNNReal : ℝ) ^ 2 := by
      rw [hX.map_eq_gaussianReal, hcenter, integral_pow_four_gaussianReal]
    _ = _ := by rw [Real.coe_toNNReal _ (variance_nonneg X μ)]

/-- The original raw covariance law gives the exact variance of an ordered increment. -/
theorem variance_increment (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    {s t : ℝ≥0} (hst : s ≤ t) (x : V) :
    Var[fun ω ↦ N.W t x ω - N.W s x ω; μ] = ((t : ℝ) - s) * N.covariance x x := by
  have := N.gaussian.isProbabilityMeasure
  have hs := (N.gaussian.hasGaussianLaw_eval (s, x)).memLp_two
  have ht := (N.gaussian.hasGaussianLaw_eval (t, x)).memLp_two
  change Var[N.W t x - N.W s x; μ] = _
  rw [← covariance_self (ht.sub hs).aemeasurable,
    covariance_sub_sub ht hs ht hs]
  simp_rw [GaussianIncrementIndependence.covariance_eq_min N.W N.covariance
    N.gaussian N.centered N.moment]
  simp only [min_self, min_eq_left (show (s : ℝ) ≤ t from hst),
    min_eq_right (show (s : ℝ) ≤ t from hst)]
  ring

/-- Exact fourth moment of an ordered noise increment, with no diagonal bound. -/
theorem integral_increment_pow_four (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    {s t : ℝ≥0} (hst : s ≤ t) (x : V) :
    (∫ ω, (N.W t x ω - N.W s x ω) ^ 4 ∂μ) =
      3 * (((t : ℝ) - s) * N.covariance x x) ^ 2 := by
  have hG := N.gaussian.hasGaussianLaw_fun_sub (s := (t, x)) (t := (s, x))
  have hz : (∫ ω, N.W t x ω - N.W s x ω ∂μ) = 0 := by
    rw [integral_sub (N.gaussian.hasGaussianLaw_eval (t, x)).integrable
      (N.gaussian.hasGaussianLaw_eval (s, x)).integrable, N.centered, N.centered, sub_self]
  rw [integral_pow_four_of_hasGaussianLaw hG hz, variance_increment N hst x]

/-- Markov's fourth-moment bound in the actual sample measure. -/
theorem measure_abs_gt_le_fourth {X : Ω → ℝ} (hX : Measurable X)
    (hXi : Integrable (fun ω ↦ X ω ^ 4) μ) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < |X ω|} ≤ ENNReal.ofReal ((∫ ω, X ω ^ 4 ∂μ) / ε ^ 4) := by
  have hε4 : 0 < ε ^ 4 := pow_pos hε 4
  calc
    _ ≤ μ {ω | ENNReal.ofReal (ε ^ 4) ≤ ENNReal.ofReal (X ω ^ 4)} := by
      apply measure_mono
      intro ω hω
      apply ENNReal.ofReal_le_ofReal
      calc
        ε ^ 4 ≤ |X ω| ^ 4 := pow_le_pow_left₀ hε.le hω.le 4
        _ = X ω ^ 4 := (show Even 4 from by decide).pow_abs _
    _ ≤ (∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ) / ENNReal.ofReal (ε ^ 4) :=
      meas_ge_le_lintegral_div (by fun_prop) (by positivity) ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hXi
        (Filter.Eventually.of_forall (fun ω ↦ by positivity)), ENNReal.ofReal_div_of_pos hε4]

/-- Gaussian fourth-moment control of any ordered original noise increment. -/
theorem measure_increment_abs_gt (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    {s t : ℝ≥0} (hst : s ≤ t) (x : V) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < |N.W t x ω - N.W s x ω|} ≤
      ENNReal.ofReal (3 * (((t : ℝ) - s) * N.covariance x x) ^ 2 / ε ^ 4) := by
  have hG := N.gaussian.hasGaussianLaw_fun_sub (s := (t, x)) (t := (s, x))
  have hI : Integrable (fun ω ↦ (N.W t x ω - N.W s x ω) ^ 4) μ := by
    simpa only [Real.norm_eq_abs, (show Even 4 from by decide).pow_abs] using
      (hG.memLp (p := 4) (by norm_num)).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hm := measure_abs_gt_le_fourth (X := fun ω ↦ N.W t x ω - N.W s x ω)
    ((N.measurable t x).sub (N.measurable s x)) hI hε
  rw [integral_increment_pow_four N hst x] at hm
  exact hm

/-- The actual probability bound for each adjacent dyadic edge, at rate `(7/8)^n`. -/
theorem measure_dyadic_edge (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    (x : V) (n k : ℕ) :
    μ {ω | (7 / 8 : ℝ) ^ n <
      |N.W ((k + 1 : ℝ≥0) / 2 ^ n) x ω - N.W ((k : ℝ≥0) / 2 ^ n) x ω|} ≤
      ENNReal.ofReal (3 * N.covariance x x ^ 2 * (1024 / 2401 : ℝ) ^ n) := by
  have hst : (k : ℝ≥0) / 2 ^ n ≤ (k + 1 : ℝ≥0) / 2 ^ n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_succ k
  have hd : (((k + 1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) -
      (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ n := by
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, NNReal.coe_one]
    calc
      _ = 1 / (2 : ℝ) ^ n := by ring
      _ = _ := by rw [div_pow]; simp
  have hm := measure_increment_abs_gt N hst x (ε := (7 / 8 : ℝ) ^ n) (by positivity)
  rw [hd] at hm
  have he : 3 * ((1 / 2 : ℝ) ^ n * N.covariance x x) ^ 2 /
      ((7 / 8 : ℝ) ^ n) ^ 4 =
      3 * N.covariance x x ^ 2 * (1024 / 2401 : ℝ) ^ n := by
    have hp (a : ℝ) (j : ℕ) : (a ^ n) ^ j = (a ^ j) ^ n := by
      rw [← pow_mul, Nat.mul_comm n j, pow_mul]
    rw [mul_pow, hp (1 / 2) 2, hp (7 / 8) 4]
    calc
      _ = 3 * N.covariance x x ^ 2 *
          (((1 / 2 : ℝ) ^ 2) ^ n / ((7 / 8 : ℝ) ^ 4) ^ n) := by ring
      _ = _ := by rw [← div_pow]; norm_num
  rwa [he] at hm

/-- The finite union of bad adjacent-grid increments on a bounded time range. -/
def dyadicBad (N : IntrinsicSimpleIntegral.Noise Ω V μ) (x : V) (m n : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (m * 2 ^ n + 1),
    {ω | (7 / 8 : ℝ) ^ n <
      |N.W ((k + 1 : ℝ≥0) / 2 ^ n) x ω - N.W ((k : ℝ≥0) / 2 ^ n) x ω|}

/-- The actual bounded-grid bad event has a geometric probability bound. -/
theorem measure_dyadicBad_le (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    (x : V) (m n : ℕ) :
    μ (dyadicBad N x m n) ≤
      ENNReal.ofReal (3 * N.covariance x x ^ 2 * (m + 1) * (2048 / 2401 : ℝ) ^ n) := by
  classical
  have hcount : m * 2 ^ n + 1 ≤ (m + 1) * 2 ^ n := by
    have hp : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_pow n 2 (by decide)
    nlinarith
  calc
    _ ≤ ∑ k ∈ Finset.range (m * 2 ^ n + 1), μ {ω | (7 / 8 : ℝ) ^ n <
        |N.W ((k + 1 : ℝ≥0) / 2 ^ n) x ω - N.W ((k : ℝ≥0) / 2 ^ n) x ω|} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (m * 2 ^ n + 1),
        ENNReal.ofReal (3 * N.covariance x x ^ 2 * (1024 / 2401 : ℝ) ^ n) :=
      Finset.sum_le_sum (fun k _ ↦ measure_dyadic_edge N x n k)
    _ = ENNReal.ofReal (((m * 2 ^ n + 1 : ℕ) : ℝ) *
        (3 * N.covariance x x ^ 2 * (1024 / 2401 : ℝ) ^ n)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (p := ((m * 2 ^ n + 1 : ℕ) : ℝ)) (by positivity),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((((m + 1) * 2 ^ n : ℕ) : ℝ) *
        (3 * N.covariance x x ^ 2 * (1024 / 2401 : ℝ) ^ n)) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcount
    _ = _ := by
      congr 1
      push_cast
      calc
        _ = 3 * N.covariance x x ^ 2 * ((m : ℝ) + 1) *
            ((2 : ℝ) ^ n * (1024 / 2401 : ℝ) ^ n) := by ring
        _ = _ := by rw [← mul_pow]; norm_num

/-- On every bounded time range, all sufficiently fine adjacent dyadic increments
are bounded by `(7/8)^n` almost surely. -/
theorem ae_eventually_dyadic_bound (N : IntrinsicSimpleIntegral.Noise Ω V μ) (x : V) :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ k ≤ m * 2 ^ n,
      |N.W ((k + 1 : ℝ≥0) / 2 ^ n) x ω - N.W ((k : ℝ≥0) / 2 ^ n) x ω| ≤
        (7 / 8 : ℝ) ^ n := by
  apply ae_all_iff.mpr
  intro m
  have hsum : (∑' n, μ (dyadicBad N x m n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (measure_dyadicBad_le N x m))
    apply Summable.tsum_ofReal_ne_top
    exact (summable_geometric_of_abs_lt_one (by norm_num :
      |(2048 / 2401 : ℝ)| < 1)).mul_left (3 * N.covariance x x ^ 2 * (m + 1))
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  intro k hk
  by_contra hbad
  apply hn
  simp only [dyadicBad, Set.mem_iUnion, Finset.mem_range]
  exact ⟨k, Nat.lt_succ_iff.mpr hk, lt_of_not_ge hbad⟩

/-- A measurable full-measure event of local eventual dyadic increment control. -/
def good (N : IntrinsicSimpleIntegral.Noise Ω V μ) (x : V) : Set Ω :=
  ⋂ m : ℕ, ⋃ K : ℕ, ⋂ n : ℕ, ⋂ (_ : K ≤ n), (dyadicBad N x m n)ᶜ

/-- Each bounded-grid bad event is genuinely measurable. -/
theorem measurableSet_dyadicBad (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    (x : V) (m n : ℕ) : MeasurableSet (dyadicBad N x m n) := by
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro _hk
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using measurableSet_lt measurable_const
    (((N.measurable _ x).sub (N.measurable _ x)).norm)

/-- The countable good event is measurable. -/
theorem measurableSet_good (N : IntrinsicSimpleIntegral.Noise Ω V μ) (x : V) :
    MeasurableSet (good N x) := by
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro K
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro _hKn
  exact (measurableSet_dyadicBad N x m n).compl

/-- The actual good event has full sample measure. -/
theorem ae_good (N : IntrinsicSimpleIntegral.Noise Ω V μ) (x : V) :
    ∀ᵐ ω ∂μ, ω ∈ good N x := by
  filter_upwards [ae_eventually_dyadic_bound N x] with ω hω
  simp only [good, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff]
  intro m
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hω m)
  refine ⟨K, ?_⟩
  intro n hn hb
  simp only [dyadicBad, Set.mem_iUnion, Finset.mem_range] at hb
  obtain ⟨k, hk, hbad⟩ := hb
  exact (not_lt_of_ge (hK n hn k (Nat.le_of_lt_succ hk))) hbad

/-- Paths on the good event satisfy the actual deterministic dyadic regularity criterion. -/
theorem regular_of_good (N : IntrinsicSimpleIntegral.Noise Ω V μ) (x : V)
    {ω : Ω} (hω : ω ∈ good N x) :
    DyadicPathExtension.Regular (fun t ↦ N.W t x ω) (7 / 8) := by
  apply DyadicPathExtension.regular_of_eventually _ (by norm_num : (0 : ℝ) < 7 / 8)
  simp only [good, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff] at hω
  intro m
  obtain ⟨K, hK⟩ := hω m
  refine ⟨K, ?_⟩
  intro n hn k hk
  simp only [DyadicPathExtension.grid, Nat.cast_add, Nat.cast_one, Real.dist_eq]
  apply le_of_not_gt
  intro hbad
  apply hK n hn
  simp only [dyadicBad, Set.mem_iUnion, Finset.mem_range]
  exact ⟨k, Nat.lt_succ_iff.mpr hk, hbad⟩

/-- Continuous coordinate modification constructed from left dyadic limits,
with zero paths on the measurable exceptional event. -/
def version (N : IntrinsicSimpleIntegral.Noise Ω V μ) (x : V) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ if ω ∈ good N x then
    DyadicPathExtension.limitPath (fun u ↦ N.W u x ω) t else 0

/-- Every selected coordinate path is continuous, including exceptional samples. -/
theorem continuous_version_path (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    (x : V) (ω : Ω) : Continuous (fun t ↦ version N x t ω) := by
  by_cases hω : ω ∈ good N x
  · simpa only [version, hω, ite_true] using
      DyadicPathExtension.continuous_limitPath (fun u ↦ N.W u x ω)
        (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
        (regular_of_good N x hω)
  · simpa only [version, hω, ite_false] using
      (continuous_const : Continuous (fun _ : ℝ≥0 ↦ (0 : ℝ)))

/-- Repaired dyadic sections converge pointwise everywhere to the selected version. -/
theorem tendsto_repaired_sections (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    (x : V) (t : ℝ≥0) (ω : Ω) :
    Filter.Tendsto (fun n : ℕ ↦ if ω ∈ good N x then
      N.W (DyadicPathExtension.roundTime n t) x ω else 0) Filter.atTop
      (𝓝 (version N x t ω)) := by
  by_cases hω : ω ∈ good N x
  · simpa only [version, hω, ite_true] using
      DyadicPathExtension.tendsto_limitPath (fun u ↦ N.W u x ω)
        (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
        (regular_of_good N x hω) t
  · simpa only [version, hω, ite_false] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 0))

/-- Every selected coordinate time section is measurable in the ambient sample σ-algebra. -/
theorem measurable_version (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    (x : V) (t : ℝ≥0) : Measurable (version N x t) := by
  apply measurable_of_tendsto_metrizable (fun n ↦
    Measurable.ite (measurableSet_good N x)
      (N.measurable (DyadicPathExtension.roundTime n t) x) measurable_const)
  exact tendsto_pi_nhds.mpr (fun ω ↦ tendsto_repaired_sections N x t ω)

/-- Rounded-time original noise sections converge in measure to the fixed-time section. -/
theorem tendstoInMeasure_roundTime (N : IntrinsicSimpleIntegral.Noise Ω V μ)
    (x : V) (t : ℝ≥0) :
    TendstoInMeasure μ (fun n : ℕ ↦ N.W (DyadicPathExtension.roundTime n t) x)
      Filter.atTop (N.W t x) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hbound n : μ {ω | ε ≤ dist (N.W (DyadicPathExtension.roundTime n t) x ω)
      (N.W t x ω)} ≤ ENNReal.ofReal (3 *
      (((t : ℝ) - DyadicPathExtension.roundTime n t) * N.covariance x x) ^ 2 / (ε / 2) ^ 4) := by
    apply le_trans (measure_mono ?_)
      (measure_increment_abs_gt N (DyadicPathExtension.roundTime_le n t) x hε2)
    intro ω hω
    have hd : ε ≤ |N.W t x ω - N.W (DyadicPathExtension.roundTime n t) x ω| := by
      simpa only [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm] using hω
    exact lt_of_lt_of_le (by linarith : ε / 2 < ε) hd
  have hround : Filter.Tendsto (fun n : ℕ ↦
      (DyadicPathExtension.roundTime n t : ℝ)) Filter.atTop (𝓝 (t : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (DyadicPathExtension.tendsto_roundTime t)
  have hreal : Filter.Tendsto (fun n : ℕ ↦ 3 *
      (((t : ℝ) - DyadicPathExtension.roundTime n t) * N.covariance x x) ^ 2 / (ε / 2) ^ 4)
      Filter.atTop (𝓝 0) := by
    convert ((((tendsto_const_nhds (x := (t : ℝ))).sub hround).mul_const
      (N.covariance x x)).pow 2).const_mul 3 |>.div_const ((ε / 2) ^ 4) using 1; simp
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hu : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (3 *
      (((t : ℝ) - DyadicPathExtension.roundTime n t) * N.covariance x x) ^ 2 / (ε / 2) ^ 4))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) Filter.atTop (𝓝 0))
    hu (fun _ ↦ bot_le) hbound

/-- The selected continuous coordinate process is a modification of the original
noise at every fixed time, not an indistinguishability assertion about arbitrary paths. -/
theorem version_ae_eq (N : IntrinsicSimpleIntegral.Noise Ω V μ) (x : V) (t : ℝ≥0) :
    version N x t =ᵐ[μ] N.W t x := by
  have := N.gaussian.isProbabilityMeasure
  have hAE : ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦ N.W (DyadicPathExtension.roundTime n t) x ω) Filter.atTop
      (𝓝 (version N x t ω)) := by
    filter_upwards [ae_good N x] with ω hω
    simpa only [version, hω, ite_true] using
      DyadicPathExtension.tendsto_limitPath (fun u ↦ N.W u x ω)
        (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
        (regular_of_good N x hω) t
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (N.measurable (DyadicPathExtension.roundTime n t) x).aestronglyMeasurable) hAE)
    (tendstoInMeasure_roundTime N x t)

end PAM.ContinuousNoise
