module

public import PAM.WienerExponentialPairing
public import PAM.WienerDamping
public import PAM.OrthogonalL2Series
public import PAM.WickPolynomial

/-!
# Actual multiple-Wiener-integral expansion of the isonormal exponential

The pure tensor terms are constructed using the existing all-order integrals.
Their square summability, exact energy and computed exponential pairings force
the L2 sum to equal the actual exponential. Ambient chaos completeness is not used.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.WienerExponentialSeries

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The actual normalized n-th pure-tensor Wiener integral, including scalar order zero. -/
def term (h : OrderedWienerFirst.Domain G N) (n : ℕ) : Lp ℝ 2 μ :=
  (n.factorial : ℝ)⁻¹ • OrderedWienerFull.integral G N n
    (WienerDiagonalTensor.diagonal (OrderedWienerFirst.Domain G N) n h)

/-- The n! normalization has its exact original covariance energy. -/
theorem norm_term_sq (h : OrderedWienerFirst.Domain G N) (n : ℕ) :
    ‖term G N h n‖ ^ 2 = (‖h‖ ^ 2) ^ n / n.factorial := by
  rw [term, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    OrderedWienerFull.norm_integral_sq, WienerDiagonalTensor.norm_diagonal_sq]
  field_simp

/-- Each pure-tensor coefficient has exactly degree n in its deterministic vector. -/
theorem term_smul (h : OrderedWienerFirst.Domain G N) (r : ℝ) (n : ℕ) :
    term G N (r • h) n = r ^ n • term G N h n := by
  rw [term, WienerDiagonalTensor.diagonal_smul, map_smul, term, smul_comm]

/-- Distinct actual pure-tensor terms are orthogonal in the original noise L2 space. -/
theorem inner_term (h : OrderedWienerFirst.Domain G N) (m n : ℕ) (hmn : m ≠ n) :
    inner ℝ (term G N h m) (term G N h n) = 0 := by
  rw [term, term, real_inner_smul_left, real_inner_smul_right,
    OrderedWienerFull.inner_integral_of_ne G N m n hmn, mul_zero, mul_zero]

/-- The exact coefficient energy series is the scalar exponential series. -/
theorem hasSum_norm_sq (h : OrderedWienerFirst.Domain G N) :
    HasSum (fun n ↦ ‖term G N h n‖ ^ 2) (Real.exp (‖h‖ ^ 2)) := by
  simp only [norm_term_sq]
  exact WickPolynomial.hasSum_exp (‖h‖ ^ 2)

/-- Proved orthogonal-family summation gives a genuine L2 sum for these actual terms. -/
theorem summable_term (h : OrderedWienerFirst.Domain G N) : Summable (term G N h) := by
  let f (n : ℕ) := (Real.sqrt (n.factorial : ℝ))⁻¹ •
    WienerDiagonalTensor.diagonal (OrderedWienerFirst.Domain G N) n h
  have he (n : ℕ) : WienerDamping.normalized G N n (f n) = term G N h n := by
    rw [WienerDamping.normalized_apply]
    simp only [f, map_smul, smul_smul, term]
    have hs : (Real.sqrt (n.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹ =
        (n.factorial : ℝ)⁻¹ := by
      rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hs]
  have hn : Summable (fun n ↦ ‖f n‖ ^ 2) := by
    have hh := (hasSum_norm_sq G N h).summable
    simpa only [← he, (WienerDamping.normalized G N _).norm_map] using hh
  have hs := ((WienerDamping.orthogonalFamily G N).summable_iff_norm_sq_summable f).mpr hn
  simpa only [he] using hs

/-- The computed exponential pairing is exactly the energy of each normalized term. -/
theorem inner_exponential_term (h : OrderedWienerFirst.Domain G N) (n : ℕ) :
    inner ℝ (WienerExponentialPairing.value G N h) (term G N h n) =
      ‖term G N h n‖ ^ 2 := by
  rw [term, real_inner_smul_right, WienerExponentialPairing.inner_integral_diagonal]
  rw [← term, norm_term_sq]
  ring

/-- The actual isonormal Wick exponential equals its full pure-tensor Wiener series in L2. -/
theorem hasSum_term (h : OrderedWienerFirst.Domain G N) :
    HasSum (term G N h) (WienerExponentialPairing.value G N h) := by
  let S := ∑' n, term G N h n
  have hs : HasSum (term G N h) S := (summable_term G N h).hasSum
  have hnorm : ‖S‖ ^ 2 = Real.exp (‖h‖ ^ 2) :=
    (OrthogonalL2Series.hasSum_norm_sq (term G N h) S hs (inner_term G N h)).unique
      (hasSum_norm_sq G N h)
  have hi : inner ℝ (WienerExponentialPairing.value G N h) S = Real.exp (‖h‖ ^ 2) := by
    have hp := (innerSL ℝ (WienerExponentialPairing.value G N h)).hasSum hs
    simp only [innerSL_apply_apply, inner_exponential_term] at hp
    exact hp.unique (hasSum_norm_sq G N h)
  have he : WienerExponentialPairing.value G N h = S := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hz : ‖WienerExponentialPairing.value G N h - S‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, WienerExponentialPairing.norm_value_sq, hnorm, hi]
      ring
    exact (sq_eq_zero_iff).mp hz
  exact he ▸ hs

end PAM.WienerExponentialSeries
