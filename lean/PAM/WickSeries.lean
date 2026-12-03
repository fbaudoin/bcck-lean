module

public import PAM.WickPolynomial
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Absolute L2 convergence of explicit Wick-polynomial series

A single square-integrable exponential envelope controls the degree-`n`
coefficient by `2⁻ⁿ`. Thus the actual polynomial L2 classes are absolutely
summable and their sum is the literal compensated exponential. This analytic
result does not identify these polynomials with a multiple Wiener integral.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Topology ENNReal

noncomputable section

namespace PAM.WickSeries

variable {A : Type*} [MeasurableSpace A] {ν : Measure A}

/-- The common envelope for the scaled polynomial coefficients. -/
def envelope (X v : A → ℝ) (a : A) : ℝ := Real.exp (2 * |X a| + 2 * v a)

omit [MeasurableSpace A] in
/-- The exponential envelope is bounded by two ordinary signed exponentials. -/
theorem envelope_le (X v : A → ℝ) (a : A) :
    envelope X v a ≤ Real.exp (2 * X a + 2 * v a) +
      Real.exp (-2 * X a + 2 * v a) := by
  unfold envelope
  rcases le_total 0 (X a) with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos h]
    have he : 2 * -X a + 2 * v a = -2 * X a + 2 * v a := by ring
    rw [he]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- Each finite coefficient is measurable under measurable linear and variance fields. -/
theorem measurable_coefficient {X v : A → ℝ} (hX : Measurable X) (hv : Measurable v)
    (n : ℕ) : Measurable (fun a ↦ WickPolynomial.coefficient (X a) (v a) n) := by
  unfold WickPolynomial.coefficient WickPolynomial.term
  fun_prop

/-- Absolute L2 summability and an actual a.e. scalar series identify the L2 sum. -/
theorem hasSum_toLp_of_ae {F : ℕ → A → ℝ} {f : A → ℝ}
    (hF : ∀ n, MemLp (F n) 2 ν) (hf : MemLp f 2 ν)
    (hs : Summable (fun n ↦ ‖(hF n).toLp (F n)‖))
    (ha : ∀ᵐ a ∂ν, HasSum (fun n ↦ F n a) (f a)) :
    HasSum (fun n ↦ (hF n).toLp (F n)) (hf.toLp f) := by
  have hfinite : (∑' n, ‖(hF n).toLp (F n)‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hs
  have hid : (∑' n, (hF n).toLp (F n)) = hf.toLp f := by
    apply Lp.ext
    filter_upwards [Lp.hasSum_coeFn_tsum hfinite,
      ae_all_iff.mpr (fun n ↦ (hF n).coeFn_toLp), hf.coeFn_toLp, ha]
      with a hsum hc hfa hactual
    rw [hfa]
    have heq : (fun n ↦ (hF n).toLp (F n) a) = (fun n ↦ F n a) := funext hc
    rw [heq] at hsum
    exact hsum.unique hactual
  exact hid ▸ hs.of_norm.hasSum

variable (X v : A → ℝ) (hX : Measurable X) (hv : Measurable v)
variable (hn : ∀ a, 0 ≤ v a) (he : MemLp (envelope X v) 2 ν)
include hX hv hn he

/-- The finite polynomial has actual L2 membership, with no asserted chaos membership. -/
theorem memLp_coefficient (n : ℕ) :
    MemLp (fun a ↦ WickPolynomial.coefficient (X a) (v a) n) 2 ν := by
  apply (he.const_mul ((1 / 2 : ℝ) ^ n)).mono'
    (measurable_coefficient hX hv n).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun a ↦
    WickPolynomial.norm_coefficient_le_geometric (X a) (v a) (hn a) n)

/-- The actual degree-`n` polynomial L2 class. -/
def coefficientLp (n : ℕ) : Lp ℝ 2 ν :=
  (memLp_coefficient X v hX hv hn he n).toLp
    (fun a ↦ WickPolynomial.coefficient (X a) (v a) n)

/-- Its L2 norm has a summable geometric bound. -/
theorem norm_coefficientLp_le (n : ℕ) :
    ‖coefficientLp X v hX hv hn he n‖ ≤ (1 / 2 : ℝ) ^ n * ‖he.toLp (envelope X v)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(memLp_coefficient X v hX hv hn he n).coeFn_toLp,
    he.coeFn_toLp] with a hc ha
  unfold coefficientLp
  rw [hc, ha]
  unfold envelope
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    WickPolynomial.norm_coefficient_le_geometric (X a) (v a) (hn a) n

/-- Absolute norm summability justifies all continuous linear exchanges in L2. -/
theorem summable_norm_coefficientLp :
    Summable (fun n ↦ ‖coefficientLp X v hX hv hn he n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_coefficientLp_le X v hX hv hn he)
  exact (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_right _

/-- The literal compensated exponential itself has actual L2 membership. -/
theorem memLp_exponential : MemLp (fun a ↦ Real.exp (X a - v a / 2)) 2 ν := by
  apply he.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro a
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have ha := le_abs_self (X a)
  have hb := abs_nonneg (X a)
  have hc := hn a
  linarith

/-- The sum is the actual exponential L2 class, rather than a supplied abstract limit. -/
theorem hasSum_coefficientLp :
    HasSum (coefficientLp X v hX hv hn he)
      ((memLp_exponential X v hX hv hn he).toLp (fun a ↦ Real.exp (X a - v a / 2))) := by
  have hs := summable_norm_coefficientLp X v hX hv hn he
  have hf : (∑' n, ‖coefficientLp X v hX hv hn he n‖ₑ) ≠ ⊤ := by
    exact tsum_enorm_ne_top_iff_summable_norm.mpr hs
  have hid : (∑' n, coefficientLp X v hX hv hn he n) =
      (memLp_exponential X v hX hv hn he).toLp (fun a ↦ Real.exp (X a - v a / 2)) := by
    apply Lp.ext
    filter_upwards [Lp.hasSum_coeFn_tsum hf,
      ae_all_iff.mpr (fun n ↦ (memLp_coefficient X v hX hv hn he n).coeFn_toLp),
      (memLp_exponential X v hX hv hn he).coeFn_toLp] with a ha hc hexp
    rw [hexp]
    have hp := WickPolynomial.hasSum_coefficient (X a) (v a)
    have heq : (fun n ↦ coefficientLp X v hX hv hn he n a) =
        (fun n ↦ WickPolynomial.coefficient (X a) (v a) n) := funext hc
    rw [heq] at ha
    exact ha.unique hp
  exact hid ▸ hs.of_norm.hasSum

end PAM.WickSeries
