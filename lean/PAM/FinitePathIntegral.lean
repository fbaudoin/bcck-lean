module

public import PAM.GaussianGridLaw
public import PAM.ContinuousNoise
public import PAM.GaussianWickExponential

/-!
# Actual Gaussian integrals along finite step paths

The integral is a literal sum of continuous site-noise increments. For fixed
path data it agrees with the original Gaussian increments almost surely.
Covariance, Gaussianity and compensation are proved from the original noise.
Intervals may be listed in reverse chronological order, as required by the
Feynman--Kac path integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Classical

noncomputable section

namespace PAM.FinitePathIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The original finite Gaussian increment sum at the supplied site path. -/
def raw (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, GaussianGridLaw.increment N (a i) (b i) (y i) ω

/-- The path integral using the actual continuous site versions. -/
@[irreducible] def value (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n,
    (ContinuousNoise.version N (y i) (b i) ω - ContinuousNoise.version N (y i) (a i) ω)

/-- Every fixed finite path has its original Gaussian increment sum almost surely. -/
theorem value_ae_eq_raw (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) :
    value N a b y n =ᵐ[μ] raw N a b y n := by
  have ha := ae_all_iff.mpr (fun i ↦ ContinuousNoise.version_ae_eq N (y i) (a i))
  have hb := ae_all_iff.mpr (fun i ↦ ContinuousNoise.version_ae_eq N (y i) (b i))
  filter_upwards [ha, hb] with ω ha hb
  simp only [value, raw, GaussianGridLaw.increment, ha, hb]

/-- The original finite sum is jointly Gaussian, including repeated sites and zero cells. -/
theorem gaussian_raw (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) :
    HasGaussianLaw (raw N a b y n) μ :=
  (GaussianGridLaw.gaussian_increments N a b y).hasGaussianLaw_fun_sum

/-- The continuous-version path integral has the proved Gaussian law. -/
theorem gaussian_value (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) :
    HasGaussianLaw (value N a b y n) μ :=
  (gaussian_raw N a b y n).congr (value_ae_eq_raw N a b y n).symm

/-- Its mean is exactly zero. -/
theorem integral_raw (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) :
    (∫ ω, raw N a b y n ω ∂μ) = 0 := by
  unfold raw
  rw [integral_finsetSum]
  · simp only [GaussianGridLaw.integral_increment, Finset.sum_const_zero]
  · intro i _
    exact ((GaussianGridLaw.gaussian_increments N a b y).hasGaussianLaw_eval i).integrable

/-- The actual continuous-version integral is centered on every fixed finite path. -/
theorem integral_value (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) :
    (∫ ω, value N a b y n ω ∂μ) = 0 := by
  rw [integral_congr_ae (value_ae_eq_raw N a b y n), integral_raw]

/-- Exact covariance of two arbitrary noise increments, retaining covariance signs. -/
theorem covariance_increment (a b c d : ℝ≥0) (x y : V) :
    cov[GaussianGridLaw.increment N a b x, GaussianGridLaw.increment N c d y; μ] =
      (min (b : ℝ) d - min (b : ℝ) c - min (a : ℝ) d + min (a : ℝ) c) *
        N.covariance x y := by
  have := N.gaussian.isProbabilityMeasure
  have hm (s : ℝ≥0) (z : V) := (N.gaussian.hasGaussianLaw_eval (s, z)).memLp_two
  change cov[N.W b x - N.W a x, N.W d y - N.W c y; μ] = _
  rw [covariance_sub_left (hm b x) (hm a x) ((hm d y).sub (hm c y)),
    covariance_sub_right (hm b x) (hm d y) (hm c y),
    covariance_sub_right (hm a x) (hm d y) (hm c y)]
  simp only [GaussianIncrementIndependence.covariance_eq_min N.W N.covariance N.gaussian
    N.centered N.moment]
  ring

/-- The exact signed covariance of arbitrary finite path-integral sums. -/
theorem covariance_raw (a b c d : ℕ → ℝ≥0) (y z : ℕ → V) (n m : ℕ) :
    cov[raw N a b y n, raw N c d z m; μ] =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        (min (b i : ℝ) (d j) - min (b i : ℝ) (c j) -
          min (a i : ℝ) (d j) + min (a i : ℝ) (c j)) * N.covariance (y i) (z j) := by
  have := N.gaussian.isProbabilityMeasure
  unfold raw
  rw [covariance_fun_sum_fun_sum']
  · simp_rw [covariance_increment]
  · intro i _
    exact ((GaussianGridLaw.gaussian_increments N a b y).hasGaussianLaw_eval i).memLp_two
  · intro j _
    exact ((GaussianGridLaw.gaussian_increments N c d z).hasGaussianLaw_eval j).memLp_two

/-- Signed cross covariance also holds for the actual continuous-version path integrals. -/
theorem covariance_value (a b c d : ℕ → ℝ≥0) (y z : ℕ → V) (n m : ℕ) :
    cov[value N a b y n, value N c d z m; μ] =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        (min (b i : ℝ) (d j) - min (b i : ℝ) (c j) -
          min (a i : ℝ) (d j) + min (a i : ℝ) (c j)) * N.covariance (y i) (z j) := by
  rw [← covariance_raw N a b c d y z n m]
  unfold covariance
  rw [integral_value, integral_value, integral_raw, integral_raw]
  apply integral_congr_ae
  filter_upwards [value_ae_eq_raw N a b y n, value_ae_eq_raw N c d z m]
    with ω hy hz
  rw [hy, hz]

/-- The exact diagonal compensator for disjoint path intervals. -/
@[irreducible] def energy (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((b i : ℝ) - a i) * N.covariance (y i) (y i)

/-- Reverse-chronological disjoint increments have exactly the diagonal path variance. -/
theorem variance_raw (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b j ≤ a i) :
    variance (raw N a b y n) μ = energy N a b y n := by
  have := N.gaussian.isProbabilityMeasure
  unfold raw
  rw [variance_fun_sum']
  · unfold energy
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · exact GaussianGridLaw.covariance_increment N (a i) (b i) (hab i) (y i) (y i)
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · exact GaussianGridLaw.covariance_increment_separated N _ _ _ _
          (hab i) (hsep j i h) (hab j) _ _
      · rw [covariance_comm]
        exact GaussianGridLaw.covariance_increment_separated N _ _ _ _
          (hab j) (hsep i j h) (hab i) _ _
    · exact fun h ↦ (h hi).elim
  · intro i _
    exact ((GaussianGridLaw.gaussian_increments N a b y).hasGaussianLaw_eval i).memLp_two

/-- The finite path variance is genuinely nonnegative. -/
theorem energy_nonneg (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b j ≤ a i) :
    0 ≤ energy N a b y n := by
  rw [← variance_raw N a b y n hab hsep]
  exact variance_nonneg _ _

/-- The actual finite path integral has the centered Gaussian law with its exact compensator. -/
theorem hasLaw_value (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b j ≤ a i) :
    HasLaw (value N a b y n) (gaussianReal 0 (energy N a b y n).toNNReal) μ := by
  have hr : HasLaw (raw N a b y n) (gaussianReal 0 (energy N a b y n).toNNReal) μ :=
    ⟨(gaussian_raw N a b y n).aemeasurable, by
      rw [(gaussian_raw N a b y n).map_eq_gaussianReal, integral_raw,
        variance_raw N a b y n hab hsep]⟩
  exact hr.congr (value_ae_eq_raw N a b y n)

end PAM.FinitePathIntegral
