module

public import PAM.WienerExponentialSeries
public import PAM.RealPowerSeriesUniqueness

/-!
# Identifying every explicit Wick coefficient with the existing multiple integral

The actual polynomial L2 series and the actual pure-tensor multiple-integral
series represent the same exponential at every real intensity. Scalar power
series uniqueness after continuous L2 testing identifies every coefficient.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.WienerWickCoefficient

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The explicit finite normalized Wick polynomial of the actual first integral. -/
def polynomial (h : OrderedWienerFirst.Domain G N) (n : ℕ) (ω : Ω) : ℝ :=
  WickPolynomial.coefficient (OrderedWienerFirst.integral G N h ω) (‖h‖ ^ 2) n

/-- The actual Gaussian law discharges the common exponential L2 envelope. -/
theorem memLp_envelope (h : OrderedWienerFirst.Domain G N) :
    MemLp (WickSeries.envelope (OrderedWienerFirst.integral G N h : Ω → ℝ)
      (fun _ ↦ ‖h‖ ^ 2)) 2 μ := by
  have he := GaussianWickSeries.memLp_envelope (WienerWickExponential.hasLaw_integral G N h)
    (Lp.stronglyMeasurable (OrderedWienerFirst.integral G N h)).measurable 1
  simpa only [one_mul, one_pow, Real.coe_toNNReal _ (sq_nonneg _)] using he

/-- Each actual finite polynomial has genuine L2 membership. -/
theorem memLp_polynomial (h : OrderedWienerFirst.Domain G N) (n : ℕ) :
    MemLp (polynomial G N h n) 2 μ :=
  WickSeries.memLp_coefficient _ _
    (Lp.stronglyMeasurable (OrderedWienerFirst.integral G N h)).measurable
    measurable_const (fun _ ↦ sq_nonneg _) (memLp_envelope G N h) n

/-- The actual finite polynomial L2 class. -/
def coefficient (h : OrderedWienerFirst.Domain G N) (n : ℕ) : Lp ℝ 2 μ :=
  (memLp_polynomial G N h n).toLp (polynomial G N h n)

/-- Exact a.e. finite-polynomial representative before any Wiener identification. -/
theorem coefficient_ae (h : OrderedWienerFirst.Domain G N) (n : ℕ) :
    coefficient G N h n =ᵐ[μ] polynomial G N h n := (memLp_polynomial G N h n).coeFn_toLp

/-- The analytic polynomial series sums to the actual exponential L2 class. -/
theorem hasSum_coefficient (h : OrderedWienerFirst.Domain G N) :
    HasSum (coefficient G N h) (WienerExponentialPairing.value G N h) := by
  apply WickSeries.hasSum_toLp_of_ae (fun n ↦ memLp_polynomial G N h n)
  · exact WickSeries.summable_norm_coefficientLp _ _
      (Lp.stronglyMeasurable (OrderedWienerFirst.integral G N h)).measurable
      measurable_const (fun _ ↦ sq_nonneg _) (memLp_envelope G N h)
  · apply Filter.Eventually.of_forall
    intro ω
    rw [WienerWickExponential.exponential, GaussianWickExponential.hilbert]
    exact WickPolynomial.hasSum_coefficient _ _

/-- Exact degree n scaling of the actual polynomial L2 classes. -/
theorem coefficient_smul (h : OrderedWienerFirst.Domain G N) (r : ℝ) (n : ℕ) :
    coefficient G N (r • h) n = r ^ n • coefficient G N h n := by
  have hw := Lp.coeFn_smul r (OrderedWienerFirst.integral G N h)
  rw [← map_smul] at hw
  apply Lp.ext
  filter_upwards [coefficient_ae G N (r • h) n, coefficient_ae G N h n,
    Lp.coeFn_smul (r ^ n) (coefficient G N h n), hw] with ω hc hh hs hw
  rw [hc, hs, Pi.smul_apply, smul_eq_mul, hh]
  unfold polynomial
  rw [hw, Pi.smul_apply, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    WickPolynomial.coefficient_smul]

/-- Every finite normalized Wick polynomial is exactly I_n(h tensor n)/n! in original L2. -/
theorem coefficient_eq_integral (h : OrderedWienerFirst.Domain G N) (n : ℕ) :
    coefficient G N h n = WienerExponentialSeries.term G N h n := by
  have he (z : Lp ℝ 2 μ) :
      (fun m ↦ inner ℝ z (coefficient G N h m)) =
        (fun m ↦ inner ℝ z (WienerExponentialSeries.term G N h m)) := by
    apply RealPowerSeriesUniqueness.coefficients_eq _ _
      (fun r ↦ inner ℝ z (WienerExponentialPairing.value G N (r • h)))
    · intro r
      simpa only [innerSL_apply_apply, coefficient_smul, real_inner_smul_right] using
        (innerSL ℝ z).hasSum (hasSum_coefficient G N (r • h))
    · intro r
      simpa only [innerSL_apply_apply, WienerExponentialSeries.term_smul,
        real_inner_smul_right] using
          (innerSL ℝ z).hasSum (WienerExponentialSeries.hasSum_term G N (r • h))
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← real_inner_self_eq_norm_sq, inner_sub_right,
    congrFun (he (coefficient G N h n - WienerExponentialSeries.term G N h n)) n, sub_self]

/-- Literal scalar representative of the existing normalized multiple Wiener integral. -/
theorem integral_ae_polynomial (h : OrderedWienerFirst.Domain G N) (n : ℕ) :
    WienerExponentialSeries.term G N h n =ᵐ[μ] polynomial G N h n := by
  rw [← coefficient_eq_integral]
  exact coefficient_ae G N h n

end PAM.WienerWickCoefficient
