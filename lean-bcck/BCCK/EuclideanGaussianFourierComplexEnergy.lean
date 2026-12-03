module
public import BCCK.EuclideanGaussianFourierEnergy

/-! # Real and imaginary components of Euclidean Fourier energy -/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal FourierTransform Topology InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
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
local notation "hsym" => (fun t _ x y ↦ (k).symmetric t x y)
local notation "con" => OriginalHeatContraction.norm_apply_le vol Ksrc (source_continuous n)
  (k).nonneg (k).mass hsym (n/2:ℝ) C uBound s
local notation "sym" => OriginalHeatContraction.inner_operator vol Ksrc (source_continuous n)
  (k).nonneg (k).mass hsym (n/2:ℝ) C uBound s
local notation "P" => SourceSemigroupKernelSymmetry.extend (s).operator
local notation "Et" => SemigroupEnergyEstimates.finiteEnergy (s).operator
local notation "W" => frequencyWeight n

/-- The weighted unitary Fourier density of a complex spatial L² class. -/
def complexWeightedDensity (f : ComplexSpace n) (ξ : Space n) : ℝ :=
  W ξ * ‖(𝓕 f : ComplexSpace n) ξ‖ ^ 2

/-- The finite-time unitary Fourier density of a complex spatial L² class. -/
def complexFiniteDensity (t : ℝ) (f : ComplexSpace n) (ξ : Space n) : ℝ :=
  ((1 - Real.exp (-(t * W ξ))) / t) * ‖(𝓕 f : ComplexSpace n) ξ‖ ^ 2

private theorem pair_energy (t : ℝ) (f : ComplexSpace n) :
    ((inner ℂ f f).re - (inner ℂ f (complexEvolution n t f)).re) / t =
      Et t (realPart vol f) + Et t (imagPart vol f) := by
  rw [complexEvolution, HeatComplexEvolution.evolution_apply,
    SourceHeatGeneratorIdentification.evolution_eq_extend vol Ksrc (k).measurable
      (k).nonneg (k).mass (k).symmetric (n/2:ℝ) C uBound s]
  have h₀ := inner_pair vol (realPart vol f) (imagPart vol f) (realPart vol f) (imagPart vol f)
  have h₁ := inner_pair vol (realPart vol f) (imagPart vol f)
    (P t (realPart vol f)) (P t (imagPart vol f))
  rw [← decomposition vol f] at h₀ h₁
  rw [h₀, h₁]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
    SemigroupEnergyEstimates.finiteEnergy]
  ring

private theorem frequency_norm_integrable (f : ComplexSpace n) :
    Integrable (fun ξ ↦ ‖(𝓕 f : ComplexSpace n) ξ‖ ^ 2) vol :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (𝓕 f))).mp (Lp.memLp (𝓕 f))

private theorem frequency_exp_integrable (t : ℝ) (ht : 0 ≤ t) (f : ComplexSpace n) :
    Integrable (fun ξ ↦ Real.exp (-(t * W ξ)) * ‖(𝓕 f : ComplexSpace n) ξ‖ ^ 2) vol := by
  have hc : Continuous (fun ξ ↦ Real.exp (-(t * W ξ))) := by
    unfold frequencyWeight
    fun_prop
  apply (frequency_norm_integrable n f).bdd_mul hc.aestronglyMeasurable
  filter_upwards [] with ξ
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht (frequencyWeight_nonneg n ξ))

private theorem exp_multiplier_inner (t : ℝ) (ht : 0 ≤ t) (f : ComplexSpace n) :
    inner ℂ f f - inner ℂ (𝓕 f : ComplexSpace n) (frequencyOperator n t ht (𝓕 f)) =
      Complex.ofReal (∫ ξ, ‖(𝓕 f : ComplexSpace n) ξ‖ ^ 2 -
        Real.exp (-(t * W ξ)) * ‖(𝓕 f : ComplexSpace n) ξ‖ ^ 2 ∂vol) := by
  have hp : inner ℂ (𝓕 f : ComplexSpace n) (𝓕 f) = inner ℂ f f := Lp.inner_fourier_eq f f
  rw [← hp, L2.inner_def, L2.inner_def, ← integral_complex_ofReal, ← integral_sub
    (L2.integrable_inner (𝓕 f : ComplexSpace n) (𝓕 f))
    (L2.integrable_inner (𝓕 f : ComplexSpace n) (frequencyOperator n t ht (𝓕 f)))]
  apply integral_congr_ae
  filter_upwards [frequencyOperator_ae n t ht (𝓕 f)] with ξ hξ
  rw [RCLike.inner_apply, RCLike.inner_apply, hξ, mul_assoc, Complex.mul_conj',
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, heatMultiplier]
  have h : -4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 = -(t * W ξ) := by
    unfold frequencyWeight
    ring
  rw [h]

/-- For every positive time, the Fourier finite energy is precisely the sum of
the original real finite energies of the physical real and imaginary components. -/
theorem complexFiniteEnergy_fourier (t : ℝ) (ht : 0 < t) (f : ComplexSpace n) :
    Et t (realPart vol f) + Et t (imagPart vol f) = ∫ ξ, complexFiniteDensity n t f ξ ∂vol := by
  have h := unitary_intertwines n t.toNNReal (Real.toNNReal_pos.mpr ht) f
  have he : 𝓕 (complexEvolution n t f) = frequencyOperator n t ht.le (𝓕 f) := by
    simpa only [Real.coe_toNNReal t ht.le] using h
  have hi := congrArg Complex.re (exp_multiplier_inner n t ht.le f)
  rw [Complex.sub_re, Complex.ofReal_re, ← he, Lp.inner_fourier_eq] at hi
  rw [← pair_energy, hi, ← integral_div]
  simp only [complexFiniteDensity, div_mul_eq_mul_div, sub_mul, one_mul]

/-- The Fourier density of finite positive-time energy is integrable. -/
theorem complexFiniteDensity_integrable (t : ℝ) (ht : 0 < t) (f : ComplexSpace n) :
    Integrable (complexFiniteDensity n t f) vol := by
  have h := ((frequency_norm_integrable n f).sub (frequency_exp_integrable n t ht.le f)).div_const t
  apply h.congr
  filter_upwards [] with ξ
  simp only [complexFiniteDensity, div_mul_eq_mul_div, sub_mul, one_mul, Pi.sub_apply]

theorem complexFiniteDensity_le_weighted (t : ℝ) (ht : 0 < t) (f : ComplexSpace n) (ξ : Space n) :
    complexFiniteDensity n t f ξ ≤ complexWeightedDensity n f ξ := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (div_le_iff₀ ht).mpr
  have h := Real.add_one_le_exp (-(t * W ξ))
  rw [mul_comm (W ξ) t]
  linarith

/-- Taking the physical real part sends any complex spatial L² vector of finite
weighted Fourier energy into the original real closed form, with no increase of energy. -/
theorem realPart_exists_gaussianForm (f : ComplexSpace n)
    (hf : Integrable (complexWeightedDensity n f) vol) :
    ∃ v : GaussianForm n, gaussianInclusion n v = realPart vol f ∧
      gaussianEnergy n v v ≤ ∫ ξ, complexWeightedDensity n f ξ ∂vol := by
  have hBound (t : ℝ) (ht : 0 < t) :
      Et t (realPart vol f) ≤ ∫ ξ, complexWeightedDensity n f ξ ∂vol := calc
    _ ≤ Et t (realPart vol f) + Et t (imagPart vol f) :=
      le_add_of_nonneg_right (SemigroupClosedEnergy.finiteEnergy_nonneg
        (s).operator con t ht (imagPart vol f))
    _ = ∫ ξ, complexFiniteDensity n t f ξ ∂vol := complexFiniteEnergy_fourier n t ht f
    _ ≤ _ := integral_mono (complexFiniteDensity_integrable n t ht f) hf
      (complexFiniteDensity_le_weighted n t ht f)
  obtain ⟨v, hv⟩ := (SemigroupClosedEnergy.mem_range_iff_bounded (s).operator (s).continuous
    con sym (s).comp (s).zero (realPart vol f)).mpr ⟨_, hBound⟩
  refine ⟨v, hv, ?_⟩
  apply SemigroupClosedEnergy.energy_le_of_bound (s).operator (s).continuous con sym
    (s).comp (s).zero v _
  intro t ht
  exact hv ▸ hBound t ht

/-- The physical real part also contracts the full shifted form norm. -/
theorem realPart_exists_gaussianForm_norm_le (f : ComplexSpace n)
    (hf : Integrable (complexWeightedDensity n f) vol) :
    ∃ v : GaussianForm n, gaussianInclusion n v = realPart vol f ∧
      ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 + ∫ ξ, complexWeightedDensity n f ξ ∂vol := by
  obtain ⟨v, hv, hE⟩ := realPart_exists_gaussianForm n f hf
  refine ⟨v, hv, ?_⟩
  calc
    ‖v‖ ^ 2 = ‖realPart vol f‖ ^ 2 + gaussianEnergy n v v := by
      rw [gaussianForm_norm_sq_fourier, ← gaussianEnergy_fourier, hv]
    _ ≤ ‖f‖ ^ 2 + ∫ ξ, complexWeightedDensity n f ξ ∂vol := by
      apply add_le_add _ hE
      rw [norm_sq_split vol f]
      exact le_add_of_nonneg_right (sq_nonneg _)

end BCCK.EuclideanGaussianHeat
