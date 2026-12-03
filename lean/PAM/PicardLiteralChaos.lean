module

public import PAM.PicardLiteralIdentification
public import PAM.PicardMomentSeries
public import PAM.PicardSeriesConvergence

/-!
# Literal chaos series and factorial bounds under finite graph diagonal control

These consequences use the proved all-order identification. The tensor norm is
the original normalized symmetric norm. The explicit integrated signed spatial
formula and the Laplace/absolute-covariance and renewal estimates are separate
obligations; none is assumed here.
-/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.PicardLiteralChaos

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The manuscript's finite extended diagonal supplies every parameter in the
all-order literal-kernel/Picard identification, including order zero. -/
theorem integral_eq_term (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    OrderedWienerFull.integral G N n (PicardLiteralTensor.symmetric G N β f n t x) =
      (PicardConstruction.term G N β (Covariance.diagonalBound N.covariance).toReal
        Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
          f n).sectionLp t x :=
  PicardLiteralIdentification.integral_symmetric_eq_term G N β _ _ _ f n t x

/-- Literal multiple integrals sum in L² to every actual mild solution. -/
theorem solution_hasSum (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β) (t : ℝ≥0) (x : V) :
    HasSum (fun n ↦ OrderedWienerFull.integral G N n
      (PicardLiteralTensor.symmetric G N β f n t x)) (U.field.sectionLp t x) := by
  simp_rw [integral_eq_term G N β f hfin]
  exact PicardConstruction.solution_hasSum_term G N β _ _ _ f U hfin t x

/-- The literal chaos partial sums converge in probability L² uniformly over
vertices and every bounded time interval, as required in `eq:chaos_exp`. -/
theorem solution_uniform_partialSum (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β) (T : ℝ≥0) :
    TendstoUniformlyOn
      (fun k : ℕ ↦ fun p : ℝ≥0 × V ↦ ∑ n ∈ Finset.range k,
        OrderedWienerFull.integral G N n (PicardLiteralTensor.symmetric G N β f n p.1 p.2))
      (fun p ↦ U.field.sectionLp p.1 p.2) atTop {p | p.1 ≤ T} := by
  simp_rw [integral_eq_term G N β f hfin]
  exact PicardConstruction.solution_tendstoUniformlyOn_term_partialSum G N β _ _ _ f U hfin T

/-- The exact multiple-integral energy of the literal symmetric tensor is
the actual Picard energy. This is not an expansion into signed spatial integrals. -/
theorem factorial_norm_eq_term (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    (n.factorial : ℝ) * ‖PicardLiteralTensor.symmetric G N β f n t x‖ ^ 2 =
      ‖(PicardConstruction.term G N β (Covariance.diagonalBound N.covariance).toReal
        Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
          f n).sectionLp t x‖ ^ 2 := by
  rw [← OrderedWienerFull.norm_integral_sq, integral_eq_term G N β f hfin]

/-- The factorial branch of `lem:chaos-estimates` now applies to the actual
literal symmetric tensor, by the proved identification and the sharp Picard bound. -/
theorem factorial_norm_le (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    (n.factorial : ℝ) * ‖PicardLiteralTensor.symmetric G N β f n t x‖ ^ 2 ≤
      ‖f‖ ^ 2 * (β ^ 2 * (Covariance.diagonalBound N.covariance).toReal * t) ^ n /
        n.factorial := by
  rw [factorial_norm_eq_term G N β f hfin]
  exact PicardConstruction.term_moment_le_sharp G N β _ _ _ f n t x

/-- The actual solution moment is the convergent normalized literal tensor
energy series. The separate physical signed spatial/time formula is not used. -/
theorem solution_secondMoment_eq_tsum (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β) (t : ℝ≥0) (x : V) :
    (∫ ω, (U.value t x ω) ^ 2 ∂μ) =
      ∑' n, (n.factorial : ℝ) * ‖PicardLiteralTensor.symmetric G N β f n t x‖ ^ 2 := by
  simp_rw [factorial_norm_eq_term G N β f hfin]
  exact PicardConstruction.solution_secondMoment_eq_tsum_diagonalBound G N β f U hfin t x

/-- The displayed exponential bound in `eq:L2_moment` follows from the literal
tensor energy series, under the original finite extended diagonal hypothesis. -/
theorem solution_secondMoment_le_exp (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β) (t : ℝ≥0) (x : V) :
    (∫ ω, (U.value t x ω) ^ 2 ∂μ) ≤
      ‖f‖ ^ 2 * Real.exp (β ^ 2 * (Covariance.diagonalBound N.covariance).toReal * t) := by
  rw [solution_secondMoment_eq_tsum G N β f hfin U t x]
  simp_rw [factorial_norm_eq_term G N β f hfin]
  exact PicardConstruction.tsum_term_moment_le_exp G N β _ _ _ f t x

end PAM.PicardLiteralChaos
