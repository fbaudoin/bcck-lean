module

public import PAM.WienerDamping
public import PAM.PicardLiteralIntensity
public import PAM.PicardLiteralLaplace

/-!
# Exact spectral noise rescaling of the constructed PAM solution

Every identity here concerns the actual literal multiple integrals and actual
mild solutions with the same deterministic initial profile. Limit exchanges
use the proved L² chaos convergence and a constructed continuous linear map.
The log(p-1)/2 identity is the rescaling step of `prop:hypercontractivity`.
It does not supply Nelson's real-p estimate; that estimate and both requested
higher-moment bounds remain separate obligations.
-/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.PicardDamping

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Every actual solution lies in the closed span of the constructed integrals.
This follows from its own convergent series, not Gaussian-chaos completeness. -/
theorem solution_mem_chaosSpace (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β) (t : ℝ≥0) (x : V) :
    U.field.sectionLp t x ∈ WienerDamping.chaosSpace G N := by
  apply (WienerDamping.isClosed_chaosSpace G N).mem_of_tendsto
    (PicardLiteralChaos.solution_hasSum G N β f hfin U t x)
  exact Eventually.of_forall (fun s ↦ (WienerDamping.chaosSpace G N).sum_mem
    (fun n _ ↦ WienerDamping.integral_mem_chaosSpace G N n _))

/-- The actual solution series with intensity-free literal kernels and exact beta^n. -/
theorem solution_hasSum_unitKernels (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β) (t : ℝ≥0) (x : V) :
    HasSum (fun n ↦ β ^ n • OrderedWienerFull.integral G N n
      (PicardLiteralTensor.symmetric G N 1 f n t x)) (U.field.sectionLp t x) := by
  have hs := PicardLiteralChaos.solution_hasSum G N β f hfin U t x
  have he (n : ℕ) := PicardLiteralIntensity.integral_mul G N β 1 f hfin n t x
  simp only [mul_one] at he
  simpa only [he] using hs

/-- Spectral damping of a literal heat-kernel integral exactly reduces its intensity. -/
theorem damping_literal (r : ℝ≥0) (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    WienerDamping.damping G N r (OrderedWienerFull.integral G N n
      (PicardLiteralTensor.symmetric G N β f n t x)) =
      OrderedWienerFull.integral G N n
        (PicardLiteralTensor.symmetric G N (Real.exp (-(r : ℝ)) * β) f n t x) := by
  rw [WienerDamping.damping_integral, PicardLiteralIntensity.integral_mul G N _ β f hfin]
  have he : Real.exp (-((n : ℝ) * r)) = Real.exp (-(r : ℝ)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]

/-- The rescaling identity passes from finite chaos expansions to actual solutions. -/
theorem damping_solution (r : ℝ≥0) (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β)
    (U' : MildSolution.Solution G N f (Real.exp (-(r : ℝ)) * β)) (t : ℝ≥0) (x : V) :
    WienerDamping.damping G N r (U.field.sectionLp t x) = U'.field.sectionLp t x := by
  have hs := (WienerDamping.damping G N r).hasSum
    (PicardLiteralChaos.solution_hasSum G N β f hfin U t x)
  simp only [damping_literal G N r β f hfin] at hs
  exact hs.unique (PicardLiteralChaos.solution_hasSum G N _ f hfin U' t x)

/-- The damped original partial sums converge uniformly over vertices and bounded
time intervals to the actual solution at the reduced intensity. -/
theorem damping_solution_uniform_partialSum (r : ℝ≥0) (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U' : MildSolution.Solution G N f (Real.exp (-(r : ℝ)) * β)) (T : ℝ≥0) :
    TendstoUniformlyOn
      (fun k : ℕ ↦ fun p : ℝ≥0 × V ↦ ∑ n ∈ Finset.range k,
        WienerDamping.damping G N r (OrderedWienerFull.integral G N n
          (PicardLiteralTensor.symmetric G N β f n p.1 p.2)))
      (fun p ↦ U'.field.sectionLp p.1 p.2) atTop {p | p.1 ≤ T} := by
  simp only [damping_literal G N r β f hfin]
  exact PicardLiteralChaos.solution_uniform_partialSum G N _ f hfin U' T

/-- The rescaling identity already implies the L² contraction between intensities. -/
theorem norm_solution_reduced_le (r : ℝ≥0) (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β)
    (U' : MildSolution.Solution G N f (Real.exp (-(r : ℝ)) * β)) (t : ℝ≥0) (x : V) :
    ‖U'.field.sectionLp t x‖ ≤ ‖U.field.sectionLp t x‖ := by
  rw [← damping_solution G N r β f hfin U U' t x]
  exact WienerDamping.norm_damping_le G N r _

/-- Any choice of actual solutions at the reduced intensities has continuous
L² sections as the damping time varies, including time zero. -/
theorem continuous_solution_reduced (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β)
    (U' : ∀ r : ℝ≥0, MildSolution.Solution G N f (Real.exp (-(r : ℝ)) * β))
    (t : ℝ≥0) (x : V) : Continuous (fun r : ℝ≥0 ↦ (U' r).field.sectionLp t x) := by
  apply (WienerDamping.continuous_damping_apply G N (U.field.sectionLp t x)).congr
  intro r
  exact damping_solution G N r β f hfin U (U' r) t x

/-- The manuscript's nonnegative damping time, defined for every real p ≥ 2. -/
def hyperTime (p : ℝ) (hp : 2 ≤ p) : ℝ≥0 :=
  ⟨Real.log (p - 1) / 2, div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)⟩

/-- Its exponential is exactly sqrt(p-1), with no rounding of the real exponent. -/
theorem exp_hyperTime (p : ℝ) (hp : 2 ≤ p) :
    Real.exp (hyperTime p hp : ℝ) = Real.sqrt (p - 1) := by
  change Real.exp (Real.log (p - 1) / 2) = _
  rw [Real.exp_half, Real.exp_log (by linarith)]

/-- The arithmetic intensity cancellation uses the same original beta. -/
theorem reduced_hyperIntensity (p : ℝ) (hp : 2 ≤ p) (β : ℝ) :
    Real.exp (-(hyperTime p hp : ℝ)) * (β * Real.sqrt (p - 1)) = β := by
  rw [Real.exp_neg, exp_hyperTime]
  have hs : Real.sqrt (p - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  field_simp

/-- The precise log(p-1)/2 solution identity used in `prop:hypercontractivity`.
The proof supplies both scaling and convergence instead of assuming either. -/
theorem damping_solution_hyperTime (p : ℝ) (hp : 2 ≤ p) (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β)
    (U' : MildSolution.Solution G N f (β * Real.sqrt (p - 1))) (t : ℝ≥0) (x : V) :
    WienerDamping.damping G N (hyperTime p hp) (U'.field.sectionLp t x) =
      U.field.sectionLp t x := by
  have hs := (WienerDamping.damping G N (hyperTime p hp)).hasSum
    (PicardLiteralChaos.solution_hasSum G N _ f hfin U' t x)
  simp only [damping_literal G N _ _ f hfin, reduced_hyperIntensity] at hs
  exact hs.unique (PicardLiteralChaos.solution_hasSum G N β f hfin U t x)

/-- In particular the actual solution's L² norm is bounded by the enlarged-intensity
L² norm. This is only the L² consequence of rescaling, not `eq:hypercontractivity`. -/
theorem norm_solution_hyperIntensity_le (p : ℝ) (hp : 2 ≤ p) (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N f β)
    (U' : MildSolution.Solution G N f (β * Real.sqrt (p - 1))) (t : ℝ≥0) (x : V) :
    ‖U.field.sectionLp t x‖ ≤ ‖U'.field.sectionLp t x‖ := by
  rw [← damping_solution_hyperTime G N p hp β f hfin U U' t x]
  exact WienerDamping.norm_damping_le G N _ _

/-- The enlarged intensity has exactly the original beta²(p-1) square. -/
theorem hyperIntensity_sq (p : ℝ) (hp : 2 ≤ p) (β : ℝ) :
    (β * Real.sqrt (p - 1)) ^ 2 = β ^ 2 * (p - 1) := by
  rw [mul_pow, Real.sq_sqrt (by linarith)]

/-- The already checked exponential second-moment estimate at the enlarged intensity.
Nelson's inequality is still needed to turn this into the requested pth moment bound. -/
theorem enlarged_secondMoment_le_exp (p : ℝ) (hp : 2 ≤ p) (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U' : MildSolution.Solution G N f (β * Real.sqrt (p - 1))) (t : ℝ≥0) (x : V) :
    (∫ ω, (U'.value t x ω) ^ 2 ∂μ) ≤
      ‖f‖ ^ 2 * Real.exp
        (β ^ 2 * (p - 1) * (Covariance.diagonalBound N.covariance).toReal * t) := by
  simpa only [hyperIntensity_sq p hp β] using
    PicardLiteralChaos.solution_secondMoment_le_exp G N _ f hfin U' t x

/-- The original strict renewal condition discharges the enlarged-intensity
second-moment estimate, retaining its exact geometric denominator. -/
theorem enlarged_secondMoment_le_renewal (p : ℝ) (hp : 2 ≤ p) (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : β ^ 2 * (p - 1) * VolterraLaplace.laplace
      (HeatAbsoluteCovariance.kernel G N.covariance) ρ < 1)
    (U' : MildSolution.Solution G N f (β * Real.sqrt (p - 1))) (t : ℝ≥0) (x : V) :
    (∫ ω, (U'.value t x ω) ^ 2 ∂μ) ≤ ‖f‖ ^ 2 * Real.exp (ρ * t) /
      (1 - β ^ 2 * (p - 1) * VolterraLaplace.laplace
        (HeatAbsoluteCovariance.kernel G N.covariance) ρ) := by
  have hs : (β * Real.sqrt (p - 1)) ^ 2 * VolterraLaplace.laplace
      (HeatAbsoluteCovariance.kernel G N.covariance) ρ < 1 := by
    simpa only [hyperIntensity_sq p hp β] using hsmall
  simpa only [hyperIntensity_sq p hp β] using
    PicardLiteralLaplace.solution_secondMoment_le_renewal G N _ f hfin ρ hρ hs U' t x

end PAM.PicardDamping
