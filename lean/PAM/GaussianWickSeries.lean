module

public import PAM.WickSeries
public import PAM.GaussianWickExponential

/-!
# Explicit Wick-polynomial expansion of an actual scalar Gaussian exponential

The Gaussian law discharges the square-integrable envelope needed by the
generic series theorem. Variance zero, negative intensities and arbitrary
probability spaces are included. Multiple Wiener integral identification is
not a premise or a conclusion of this scalar analytic expansion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.GaussianWickSeries

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Ω → ℝ} {v : ℝ≥0}

/-- The actual compensated Gaussian exponential is square integrable at every intensity. -/
theorem memLp_scalar (hX : HasLaw X (gaussianReal 0 v) μ) (β : ℝ) :
    MemLp (GaussianWickExponential.scalar X v β) 2 μ := by
  have hm : AEStronglyMeasurable (GaussianWickExponential.scalar X v β) μ :=
    (((hX.aemeasurable.const_mul β).sub_const (β ^ 2 * v / 2)).exp).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [Real.norm_eq_abs, sq_abs, Real.rpow_two] using
    GaussianWickExponential.integrable_scalar_rpow hX β 2

omit [MeasurableSpace Ω] in
/-- A literal exponential envelope is controlled by the two opposite compensated exponentials. -/
theorem envelope_le_scalar (β : ℝ) (ω : Ω) :
    WickSeries.envelope (fun ω ↦ β * X ω) (fun _ ↦ β ^ 2 * v) ω ≤
      Real.exp (4 * β ^ 2 * v) *
        (GaussianWickExponential.scalar X v (2 * β) ω +
          GaussianWickExponential.scalar X v (-2 * β) ω) := by
  have he (a : ℝ) : Real.exp (4 * β ^ 2 * v) *
      GaussianWickExponential.scalar X v (a * β) ω =
        Real.exp (a * (β * X ω) + (4 - a ^ 2 / 2) * β ^ 2 * v) := by
    rw [GaussianWickExponential.scalar, ← Real.exp_add]
    congr 1
    ring
  rw [mul_add, he 2, he (-2)]
  convert WickSeries.envelope_le (fun ω ↦ β * X ω) (fun _ ↦ β ^ 2 * v) ω using 1
  congr 2 <;> ring

/-- Gaussian exponential moments prove the envelope hypothesis, including null variance. -/
theorem memLp_envelope (hX : HasLaw X (gaussianReal 0 v) μ) (hXm : Measurable X) (β : ℝ) :
    MemLp (WickSeries.envelope (fun ω ↦ β * X ω) (fun _ ↦ β ^ 2 * v)) 2 μ := by
  apply (((memLp_scalar hX (2 * β)).add (memLp_scalar hX (-2 * β))).const_mul
    (Real.exp (4 * β ^ 2 * v))).mono' (by unfold WickSeries.envelope; fun_prop)
  apply Filter.Eventually.of_forall
  intro ω
  simpa only [WickSeries.envelope, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Pi.add_apply] using envelope_le_scalar (X := X) (v := v) β ω

end PAM.GaussianWickSeries
