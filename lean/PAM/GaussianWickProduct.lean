module

public import PAM.GaussianWickExponential

/-!
# Finite Gaussian Wick products with signed pair interactions

On an actual isonormal Hilbert domain, a finite product of compensated
exponentials is one compensated exponential times its exact pair interaction.
The product is genuinely integrable, including the empty family and degenerate
covariance. No spatial covariance bound or positivity of pairings is required.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace PAM.GaussianWickProduct

variable {ι H : Type*} [Fintype ι] [LinearOrder ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact sum over unordered pairs, written using the given finite order. -/
def interaction (h : ι → H) : ℝ := ∑ i, ∑ j, if i < j then inner ℝ (h i) (h j) else 0

/-- Expanding the Hilbert norm separates every diagonal and counts each strict pair twice. -/
theorem norm_sum_sq (h : ι → H) :
    ‖∑ i, h i‖ ^ 2 = ∑ i, ‖h i‖ ^ 2 + 2 * interaction h := by
  have he (i j : ι) : inner ℝ (h i) (h j) =
      (if i = j then ‖h i‖ ^ 2 else 0) +
        (if i < j then inner ℝ (h i) (h j) else 0) +
          (if j < i then inner ℝ (h j) (h i) else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, not_lt_of_gt hij]
    · simp
    · simp [hji, hji.ne.symm, not_lt_of_gt hji, real_inner_comm]
  have ht : (∑ i : ι, ∑ j : ι, inner ℝ (h i) (h j)) =
      ∑ i : ι, ∑ j : ι, ((if i = j then ‖h i‖ ^ 2 else 0) +
        (if i < j then inner ℝ (h i) (h j) else 0) +
          (if j < i then inner ℝ (h j) (h i) else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ ↦ he i j)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  rw [ht]
  simp only [Finset.sum_add_distrib]
  have hd : (∑ i : ι, ∑ j : ι, if i = j then ‖h i‖ ^ 2 else 0) = ∑ i, ‖h i‖ ^ 2 := by
    simp
  have hp : (∑ i : ι, ∑ j : ι, if j < i then inner ℝ (h j) (h i) else 0) =
      interaction h := Finset.sum_comm
  rw [hd, hp]
  unfold interaction
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : H →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- The finite product identity holds for actual L2 representatives a.e. -/
theorem prod_ae (h : ι → H) :
    (fun ω ↦ ∏ i, GaussianWickExponential.hilbert W (h i) ω) =ᵐ[μ]
      (fun ω ↦ Real.exp (interaction h) * GaussianWickExponential.hilbert W (∑ i, h i) ω) := by
  have he := Lp.coeFn_finsetSum Finset.univ (fun i ↦ W (h i))
  rw [← map_sum] at he
  filter_upwards [he] with ω hω
  simp only [GaussianWickExponential.hilbert, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [hω, Finset.sum_apply, norm_sum_sq]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

variable (hLaw : ∀ h : H, HasLaw (W h : Ω → ℝ) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) μ)
include hLaw

/-- The entire finite product is genuinely integrable, with signed interactions unchanged. -/
theorem integrable_prod (h : ι → H) :
    Integrable (fun ω ↦ ∏ i, GaussianWickExponential.hilbert W (h i) ω) μ :=
  ((GaussianWickExponential.integrable_hilbert W hLaw (∑ i, h i)).const_mul
    (Real.exp (interaction h))).congr (prod_ae W h).symm

/-- The exact finite Gaussian product expectation is the exponential of strict pairings. -/
theorem integral_prod (h : ι → H) :
    (∫ ω, ∏ i, GaussianWickExponential.hilbert W (h i) ω ∂μ) =
      Real.exp (interaction h) := by
  rw [integral_congr_ae (prod_ae W h), integral_const_mul,
    GaussianWickExponential.integral_hilbert W hLaw, mul_one]

end PAM.GaussianWickProduct
