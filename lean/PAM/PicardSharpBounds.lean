module

public import PAM.PicardConstruction
public import PAM.SharpStochasticConvolution
public import PAM.BoundedStochasticConvolutionMoments

/-!
# Sharp factorial bounds for the actual Picard terms

These are estimates of constructed iterated Itô integrals. They do not identify
the terms with symmetric tensor kernels or assert a Wiener-chaos isometry.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace PAM.PicardConstruction

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)

/-- The actual Picard energies have the sharp factorial bound, with the original
covariance-diagonal constant and no heat time-comparison loss. -/
theorem term_moment_le_sharp (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    ‖(term G N β L hL hd f n).sectionLp t x‖ ^ 2 ≤
      VolterraMajorant.remainder (‖f‖ ^ 2) (β ^ 2 * L) n t := by
  induction n generalizing t x with
  | zero =>
    rw [term, MildSolution.heatField_sectionLp]
    simpa only [VolterraMajorant.remainder, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one] using
      BoundedStochasticConvolution.norm_heatTerm_sq_le G N f t x
  | succ n ih =>
    have hc : 0 ≤ β ^ 2 * L := mul_nonneg (sq_nonneg _) hL
    have hi : IntegrableOn
        (fun s : ℝ≥0 ↦ VolterraMajorant.remainder (‖f‖ ^ 2) (β ^ 2 * L) n s)
        (Ioc 0 t) HilbertStepEnergy.timeMeasure :=
      (NNRealTimeIntegral.integrableOn_iff_intervalIntegrable _ t).mpr
        ((VolterraMajorant.continuous_remainder _ _ _).intervalIntegrable _ _)
    rw [term, convolutionField_sectionLp]
    calc
      _ ≤ β ^ 2 * L * ∫ s in Ioc 0 t,
          VolterraMajorant.remainder (‖f‖ ^ 2) (β ^ 2 * L) n s
            ∂HilbertStepEnergy.timeMeasure :=
        BoundedStochasticConvolution.norm_convolution_sq_le_sharp G N _ β t x L hL hd
          _ (fun s _ ↦ VolterraMajorant.remainder_nonneg (sq_nonneg _) hc s.coe_nonneg n)
          hi (fun s _ y ↦ ((term G N β L hL hd f n).norm_sectionLp_sq s y).symm.trans_le
            (ih s y))
      _ = _ := VolterraMajorant.integral_remainder _ _ _ t

/-- The same sharp estimate holds for the original scalar representative of
each constructed term. -/
theorem term_scalar_moment_le_sharp (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    (∫ ω, ((term G N β L hL hd f n).value t x ω) ^ 2 ∂μ) ≤
      ‖f‖ ^ 2 * (β ^ 2 * L * t) ^ n / n.factorial := by
  rw [← MildSolution.Field.norm_sectionLp_sq]
  exact term_moment_le_sharp G N β L hL hd f n t x

/-- The squared L² norms of the actual terms form a summable series, even
before any orthogonality or symmetric-kernel identification is used. -/
theorem summable_term_moment (f : G.Bounded) (t : ℝ≥0) (x : V) :
    Summable (fun n ↦ ‖(term G N β L hL hd f n).sectionLp t x‖ ^ 2) := by
  apply ((Real.summable_pow_div_factorial (β ^ 2 * L * t)).mul_left (‖f‖ ^ 2))
    |>.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
  simpa only [VolterraMajorant.remainder, mul_div_assoc] using
    term_moment_le_sharp G N β L hL hd f n t x

/-- The sum of the actual Picard energies has the sharp exponential bound.
Equality with the solution energy requires orthogonality separately. -/
theorem tsum_term_moment_le_exp (f : G.Bounded) (t : ℝ≥0) (x : V) :
    (∑' n, ‖(term G N β L hL hd f n).sectionLp t x‖ ^ 2) ≤
      ‖f‖ ^ 2 * Real.exp (β ^ 2 * L * t) := by
  have hsum := (NormedSpace.expSeries_div_hasSum_exp (β ^ 2 * L * (t : ℝ)))
    |>.mul_left (‖f‖ ^ 2)
  rw [Real.exp_eq_exp_ℝ, ← hsum.tsum_eq]
  exact Summable.tsum_le_tsum (fun n ↦ by
    simpa only [VolterraMajorant.remainder, mul_div_assoc] using
      term_moment_le_sharp G N β L hL hd f n t x)
    (summable_term_moment G N β L hL hd f t x) hsum.summable

end PAM.PicardConstruction
