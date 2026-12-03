module

public import PAM.WienerChaosCompleteness
public import PAM.WienerHypercontractivity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Nelson's bound on the full original noise-measurable L² space

The proved chaos completeness removes the former chaos-membership premise.
The action remains restricted to noise-measurable classes; the ambient sample
space is allowed to carry unrelated randomness.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.WienerAmbientHypercontractivity

/-- The manuscript's exponent condition is the exact damping condition in
Nelson's inequality, with the original time normalization. -/
theorem damping_condition (p : ℝ) (r : ℝ≥0) (hp : p ≤ 1 + Real.exp (2 * (r : ℝ))) :
    (p - 1) * Real.exp (-(r : ℝ)) ^ 2 ≤ 1 := by
  have h : p - 1 ≤ Real.exp (2 * (r : ℝ)) := by linarith
  calc
    (p - 1) * Real.exp (-(r : ℝ)) ^ 2 ≤
        Real.exp (2 * (r : ℝ)) * Real.exp (-(r : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp only [Nat.cast_ofNat, mul_neg, add_neg_cancel, Real.exp_zero]

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
  (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Every original noise-measurable L² class is fixed at time zero. -/
theorem damping_zero (F : Lp ℝ 2 μ)
    (hF : AEStronglyMeasurable[WienerChaosCompleteness.noiseSigma N] F μ) :
    WienerDamping.damping G N 0 F = F :=
  WienerDamping.damping_zero_of_mem G N F ((WienerChaosCompleteness.mem_chaosSpace_iff G N F).mpr hF)

/-- The actual damping preserves the entire noise-generated L² space. -/
theorem damping_measurable (r : ℝ≥0) (F : Lp ℝ 2 μ)
    (hF : AEStronglyMeasurable[WienerChaosCompleteness.noiseSigma N] F μ) :
    AEStronglyMeasurable[WienerChaosCompleteness.noiseSigma N] (WienerDamping.damping G N r F) μ := by
  obtain ⟨f, hf, _⟩ := WienerChaosCompleteness.exists_kernels G N F hF
  apply (WienerChaosCompleteness.mem_chaosSpace_iff G N _).mp
  apply (WienerDamping.isClosed_chaosSpace G N).mem_of_tendsto (WienerDamping.damping_hasSum G N r f F hf)
  apply Filter.Eventually.of_forall
  intro S
  exact Submodule.sum_mem _ (fun n _ ↦ Submodule.smul_mem _ _
    (WienerDamping.integral_mem_chaosSpace G N n (f n)))

/-- Nelson's exact real-order bound for every original noise-measurable L² class,
including the probability-monotonicity range 1≤p≤2. -/
theorem eLpNorm_damping_le (p : ℝ) (_hp : 1 ≤ p) (r : ℝ≥0)
    (hpr : p ≤ 1 + Real.exp (2 * (r : ℝ))) (F : Lp ℝ 2 μ)
    (hF : AEStronglyMeasurable[WienerChaosCompleteness.noiseSigma N] F μ) :
    eLpNorm (WienerDamping.damping G N r F) (ENNReal.ofReal p) μ ≤ eLpNorm F 2 μ := by
  have := N.gaussian.isProbabilityMeasure
  by_cases hp2 : 2 ≤ p
  · exact WienerHypercontractivity.eLpNorm_damping_le G N p hp2 r (damping_condition p r hpr)
      F ((WienerChaosCompleteness.mem_chaosSpace_iff G N F).mpr hF)
  · have hple : ENNReal.ofReal p ≤ 2 := by
      exact_mod_cast (show p ≤ 2 from le_of_not_ge hp2)
    apply (eLpNorm_le_eLpNorm_of_exponent_le hple).trans
    rw [← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (WienerDamping.norm_damping_le G N r F)

/-- The sharp finite bound gives genuine Lp membership. -/
theorem memLp_damping (p : ℝ) (hp : 1 ≤ p) (r : ℝ≥0)
    (hpr : p ≤ 1 + Real.exp (2 * (r : ℝ))) (F : Lp ℝ 2 μ)
    (hF : AEStronglyMeasurable[WienerChaosCompleteness.noiseSigma N] F μ) :
    MemLp (WienerDamping.damping G N r F) (ENNReal.ofReal p) μ :=
  (eLpNorm_damping_le G N p hp r hpr F hF).trans_lt (Lp.eLpNorm_lt_top F)

/-- The original n-th Wiener integrals have precisely the stated OU multiplier. -/
theorem damping_integral (r : ℝ≥0) (n : ℕ)
    (f : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    WienerDamping.damping G N r (OrderedWienerFull.integral G N n f) =
      Real.exp (-((n : ℝ) * r)) • OrderedWienerFull.integral G N n f :=
  WienerDamping.damping_integral G N r n f

/-- The same actual operators satisfy the semigroup law. -/
theorem damping_add (r s : ℝ≥0) :
    WienerDamping.damping G N (r + s) =
      (WienerDamping.damping G N r).comp (WienerDamping.damping G N s) :=
  WienerDamping.damping_add G N r s

/-- Their action is strongly continuous in the original L² topology. -/
theorem continuous_damping_apply (F : Lp ℝ 2 μ) :
    Continuous (fun r : ℝ≥0 ↦ WienerDamping.damping G N r F) :=
  WienerDamping.continuous_damping_apply G N F

end PAM.WienerAmbientHypercontractivity
