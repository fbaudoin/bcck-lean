module
public import BCCK.EuclideanGaussianUnitary
public import BCCK.OriginalHeatEnergy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The Fourier description of the original Euclidean Gaussian closed form -/

@[expose] public section
open MeasureTheory Set Filter Complex
open scoped ENNReal NNReal FourierTransform Topology InnerProductSpace
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianHeat

open HeatResolventComplexification

variable (n : ℕ)
local notation "vol" => (volume : Measure (Space n))
local notation "Ksrc" => EuclideanGaussianSource.sourceKernel n
local notation "k" => EuclideanGaussianSource.properties n
local notation "C" => EuclideanGaussianSemigroup.upperConstant n
local notation "uBound" => EuclideanGaussianSemigroup.uniform_upper n
local notation "s" => EuclideanGaussianSemigroup.semigroup n

abbrev RealSpace := Lp ℝ 2 vol

theorem source_continuous :
    ContinuousOn (fun a : ℝ × (Space n × Space n) ↦ Ksrc a.1 a.2.1 a.2.2)
      {a | 0 < a.1} :=
  (continuousOn_kernel n).congr fun _ ha ↦ PositiveTimeHeat.zeroExtend_of_pos _ ha _ _

local notation "hp" => source_continuous n
local notation "hsym" => (fun t _ x y ↦ (k).symmetric t x y)
local notation "con" => OriginalHeatContraction.norm_apply_le vol Ksrc hp
  (k).nonneg (k).mass hsym (n/2:ℝ) C uBound s
local notation "sym" => OriginalHeatContraction.inner_operator vol Ksrc hp
  (k).nonneg (k).mass hsym (n/2:ℝ) C uBound s

/-- The original real closed form attached to the Gaussian source semigroup. -/
abbrev GaussianForm := OriginalHeatEnergy.Space vol Ksrc hp
  (k).nonneg (k).mass hsym (n/2:ℝ) C uBound s

abbrev gaussianInclusion : GaussianForm n →L[ℝ] RealSpace n :=
  OriginalHeatEnergy.inclusion vol Ksrc hp (k).nonneg (k).mass hsym (n/2:ℝ) C uBound s

abbrev gaussianEnergy : GaussianForm n → GaussianForm n → ℝ :=
  OriginalHeatEnergy.energy vol Ksrc hp (k).nonneg (k).mass hsym (n/2:ℝ) C uBound s

/-- The unitary Fourier transform of the real spatial vector after complexification. -/
def realFrequency (f : RealSpace n) : ComplexSpace n := 𝓕 (ofReal vol f)

/-- The nonnegative symbol of the negative Euclidean heat generator. -/
def frequencyWeight (ξ : Space n) : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2

theorem frequencyWeight_nonneg (ξ : Space n) : 0 ≤ frequencyWeight n ξ := by
  unfold frequencyWeight
  positivity

/-- The energy density on the unitary frequency space. -/
def weightedDensity (f : RealSpace n) (ξ : Space n) : ℝ :=
  frequencyWeight n ξ * ‖realFrequency n f ξ‖ ^ 2

/-- The finite-time energy density on the unitary frequency space. -/
def finiteDensity (t : ℝ) (f : RealSpace n) (ξ : Space n) : ℝ :=
  ((1 - Real.exp (-(t * frequencyWeight n ξ))) / t) * ‖realFrequency n f ξ‖ ^ 2

private theorem frequencyNorm_integrable (f : RealSpace n) :
    Integrable (fun ξ ↦ ‖realFrequency n f ξ‖ ^ 2) vol :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (realFrequency n f))).mp
    (Lp.memLp (realFrequency n f))

private theorem multiplier_inner (f : RealSpace n) (t : ℝ) (ht : 0 ≤ t) :
    inner ℂ (realFrequency n f) (frequencyOperator n t ht (realFrequency n f)) =
      Complex.ofReal (∫ ξ, Real.exp (-(t * frequencyWeight n ξ)) * ‖realFrequency n f ξ‖ ^ 2 ∂vol) := by
  rw [← integral_complex_ofReal, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frequencyOperator_ae n t ht (realFrequency n f)] with ξ hξ
  rw [RCLike.inner_apply, hξ, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_mul, heatMultiplier]
  congr 3
  unfold frequencyWeight
  ring

private theorem evolution_frequency (f : RealSpace n) (t : ℝ) (ht : 0 < t) :
    realFrequency n (SourceSemigroupKernelSymmetry.extend (s).operator t f) =
      frequencyOperator n t ht.le (realFrequency n f) := by
  have hreal : complexEvolution n t (ofReal vol f) =
      ofReal vol (SourceSemigroupKernelSymmetry.extend (s).operator t f) := by
    rw [complexEvolution, HeatComplexEvolution.evolution_ofReal,
      SourceHeatGeneratorIdentification.evolution_eq_extend vol Ksrc (k).measurable
        (k).nonneg (k).mass (k).symmetric (n/2:ℝ) C uBound s]
  have he := unitary_intertwines n t.toNNReal (Real.toNNReal_pos.mpr ht) (ofReal vol f)
  have he' : 𝓕 (complexEvolution n t (ofReal vol f)) =
      frequencyOperator n t ht.le (realFrequency n f) := by
    simpa only [Real.coe_toNNReal t ht.le, realFrequency] using he
  rw [hreal] at he'
  exact he'

private theorem inner_heat_frequency (f : RealSpace n) (t : ℝ) (ht : 0 < t) :
    inner ℝ f (SourceSemigroupKernelSymmetry.extend (s).operator t f) =
      ∫ ξ, Real.exp (-(t * frequencyWeight n ξ)) * ‖realFrequency n f ξ‖ ^ 2 ∂vol := by
  apply Complex.ofReal_injective
  rw [← inner_ofReal, ← Lp.inner_fourier_eq]
  change inner ℂ (realFrequency n f) (realFrequency n (SourceSemigroupKernelSymmetry.extend (s).operator t f)) = _
  rw [evolution_frequency n f t ht, multiplier_inner n f t ht.le]

private theorem inner_self_frequency (f : RealSpace n) :
    inner ℝ f f = ∫ ξ, ‖realFrequency n f ξ‖ ^ 2 ∂vol := by
  apply Complex.ofReal_injective
  rw [← inner_ofReal, ← Lp.inner_fourier_eq, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
  rfl

private theorem exp_weight_integrable (f : RealSpace n) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ξ ↦ Real.exp (-(t * frequencyWeight n ξ)) * ‖realFrequency n f ξ‖ ^ 2) vol := by
  have hc : Continuous (fun ξ ↦ Real.exp (-(t * frequencyWeight n ξ))) := by
    unfold frequencyWeight
    fun_prop
  apply (frequencyNorm_integrable n f).bdd_mul hc.aestronglyMeasurable
  filter_upwards [] with ξ
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht (frequencyWeight_nonneg n ξ))

private theorem finiteDensity_integrable (f : RealSpace n) (t : ℝ) (ht : 0 < t) :
    Integrable (finiteDensity n t f) vol := by
  have h := ((frequencyNorm_integrable n f).sub (exp_weight_integrable n f t ht.le)).div_const t
  apply h.congr
  filter_upwards [] with ξ
  simp only [finiteDensity, div_mul_eq_mul_div, sub_mul, one_mul, Pi.sub_apply]

/-- The actual finite-time original heat energy is the exact Fourier integral. -/
theorem finiteEnergy_fourier (f : RealSpace n) (t : ℝ) (ht : 0 < t) :
    SemigroupEnergyEstimates.finiteEnergy (s).operator t f = ∫ ξ, finiteDensity n t f ξ ∂vol := by
  unfold SemigroupEnergyEstimates.finiteEnergy
  rw [inner_self_frequency n f, inner_heat_frequency n f t ht, ← integral_sub
    (frequencyNorm_integrable n f) (exp_weight_integrable n f t ht.le), ← integral_div]
  simp only [finiteDensity, div_mul_eq_mul_div, sub_mul, one_mul]

private theorem finiteDensity_aestronglyMeasurable (f : RealSpace n) (t : ℝ) :
    AEStronglyMeasurable (finiteDensity n t f) vol := by
  have h : Continuous (fun ξ ↦ (1 - Real.exp (-(t * frequencyWeight n ξ))) / t) := by
    unfold frequencyWeight
    fun_prop
  exact h.aestronglyMeasurable.mul (frequencyNorm_integrable n f).aestronglyMeasurable

private theorem weightedDensity_aestronglyMeasurable (f : RealSpace n) :
    AEStronglyMeasurable (weightedDensity n f) vol := by
  have h : Continuous (frequencyWeight n) := by
    unfold frequencyWeight
    fun_prop
  exact h.aestronglyMeasurable.mul (frequencyNorm_integrable n f).aestronglyMeasurable

theorem weightedDensity_nonneg (f : RealSpace n) (ξ : Space n) :
    0 ≤ weightedDensity n f ξ :=
  mul_nonneg (frequencyWeight_nonneg n ξ) (sq_nonneg _)

theorem finiteDensity_nonneg (f : RealSpace n) (t : ℝ) (ht : 0 < t) (ξ : Space n) :
    0 ≤ finiteDensity n t f ξ := by
  have h : Real.exp (-(t * frequencyWeight n ξ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (frequencyWeight_nonneg n ξ)))
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr h) ht.le) (sq_nonneg _)

theorem finiteDensity_le_weighted (f : RealSpace n) (t : ℝ) (ht : 0 < t) (ξ : Space n) :
    finiteDensity n t f ξ ≤ weightedDensity n f ξ := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (div_le_iff₀ ht).mpr
  have h := Real.add_one_le_exp (-(t * frequencyWeight n ξ))
  rw [mul_comm (frequencyWeight n ξ) t]
  linarith

theorem tendsto_finiteDensity (f : RealSpace n) (ξ : Space n) :
    Tendsto (fun t ↦ finiteDensity n t f ξ) (𝓝[>] 0) (𝓝 (weightedDensity n f ξ)) := by
  have hExp := (Real.hasDerivAt_exp (-(frequencyWeight n ξ) * (0:ℝ))).comp 0
    (hasDerivAt_const_mul (x := (0:ℝ)) (-(frequencyWeight n ξ)))
  have hDeriv : HasDerivAt (fun t ↦ Real.exp (-(frequencyWeight n ξ) * t))
      (-(frequencyWeight n ξ)) 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul, Function.comp_def] using hExp
  have hd := hDeriv.neg.tendsto_slope_zero_right.mul_const (‖realFrequency n f ξ‖ ^ 2)
  rw [neg_neg] at hd

  apply hd.congr
  intro t
  simp only [finiteDensity, zero_add, Pi.neg_apply, mul_zero, Real.exp_zero, neg_sub_neg,
    smul_eq_mul, div_eq_inv_mul, ← neg_mul]
  rw [neg_mul, neg_mul, mul_comm (frequencyWeight n ξ) t]

private theorem bounded_finiteEnergy_iff_integrable (f : RealSpace n) :
    (∃ M : ℝ, ∀ t : ℝ, 0 < t → SemigroupEnergyEstimates.finiteEnergy (s).operator t f ≤ M) ↔
      Integrable (weightedDensity n f) vol := by
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  constructor
  · rintro ⟨M, hM⟩
    have hlim (ξ : Space n) :
        liminf (fun t ↦ ENNReal.ofReal (finiteDensity n t f ξ)) (𝓝[>] 0) =
          ENNReal.ofReal (weightedDensity n f ξ) :=
      ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_finiteDensity n f ξ)).liminf_eq
    have hFatou := lintegral_liminf_le' (μ := (volume : Measure (Space n)))
      (u := 𝓝[>] (0:ℝ)) (f := fun t ξ ↦ ENNReal.ofReal (finiteDensity n t f ξ))
      (fun t ↦ (finiteDensity_aestronglyMeasurable n f t).aemeasurable.ennreal_ofReal)
    simp_rw [hlim] at hFatou
    have hInt :
        ∀ᶠ t in 𝓝[>] (0:ℝ), (∫⁻ ξ, ENNReal.ofReal (finiteDensity n t f ξ) ∂vol) ≤ ENNReal.ofReal M := by
      filter_upwards [hpos] with t ht
      rw [← ofReal_integral_eq_lintegral_ofReal (finiteDensity_integrable n f t ht)
        (ae_of_all _ (finiteDensity_nonneg n f t ht)), ← finiteEnergy_fourier n f t ht]
      exact ENNReal.ofReal_le_ofReal (hM t ht)
    apply (lintegral_ofReal_ne_top_iff_integrable (weightedDensity_aestronglyMeasurable n f)
      (ae_of_all _ (weightedDensity_nonneg n f))).mp
    exact ((hFatou.trans (liminf_le_of_frequently_le' hInt.frequently)).trans_lt
      ENNReal.ofReal_lt_top).ne
  · intro h
    refine ⟨∫ ξ, weightedDensity n f ξ ∂vol, fun t ht ↦ ?_⟩
    rw [finiteEnergy_fourier n f t ht]
    exact integral_mono (finiteDensity_integrable n f t ht) h (finiteDensity_le_weighted n f t ht)

/-- A real spatial L² class is in the original closed form domain exactly when its
unitary frequency function has integrable squared norm with the heat generator weight. -/
theorem mem_gaussianForm_iff (f : RealSpace n) :
    f ∈ Set.range (gaussianInclusion n) ↔ Integrable (weightedDensity n f) vol :=
  (SemigroupClosedEnergy.mem_range_iff_bounded (s).operator (s).continuous con sym
    (s).comp (s).zero f).trans (bounded_finiteEnergy_iff_integrable n f)

/-- The unshifted energy of the original real closed form equals its weighted
unitary Fourier integral with weight 4π² times the squared frequency norm. -/
theorem gaussianEnergy_fourier (v : GaussianForm n) :
    gaussianEnergy n v v = ∫ ξ, weightedDensity n (gaussianInclusion n v) ξ ∂vol := by
  let f := gaussianInclusion n v
  have hInt : Integrable (weightedDensity n f) vol :=
    (mem_gaussianForm_iff n f).mp ⟨v, rfl⟩
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hDom : Tendsto (fun t ↦ ∫ ξ, finiteDensity n t f ξ ∂vol)
      (𝓝[>] 0) (𝓝 (∫ ξ, weightedDensity n f ξ ∂vol)) := by
    apply tendsto_integral_filter_of_dominated_convergence (weightedDensity n f)
      (Eventually.of_forall (finiteDensity_aestronglyMeasurable n f)) _ hInt
      (ae_of_all _ (tendsto_finiteDensity n f))
    filter_upwards [hPos] with t ht
    apply ae_of_all
    intro ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (finiteDensity_nonneg n f t ht ξ)]
    exact finiteDensity_le_weighted n f t ht ξ
  have hOriginal := OriginalHeatEnergy.tendsto_finiteEnergy vol Ksrc hp
    (k).nonneg (k).mass hsym (n/2:ℝ) C uBound s v
  apply tendsto_nhds_unique hOriginal
  apply hDom.congr'
  filter_upwards [hPos] with t ht
  exact (finiteEnergy_fourier n f t ht).symm

/-- The complete norm has the original spatial L² term and the exact Fourier energy term. -/
theorem gaussianForm_norm_sq_fourier (v : GaussianForm n) :
    ‖v‖ ^ 2 = ‖gaussianInclusion n v‖ ^ 2 +
      ∫ ξ, weightedDensity n (gaussianInclusion n v) ξ ∂vol := by
  rw [← gaussianEnergy_fourier n v]
  exact OriginalHeatEnergy.norm_sq vol Ksrc hp (k).nonneg (k).mass hsym
    (n/2:ℝ) C uBound s v

end BCCK.EuclideanGaussianHeat
