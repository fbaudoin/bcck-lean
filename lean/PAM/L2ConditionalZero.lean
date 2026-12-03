module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Conditional expectation from all past-measurable L² tests

Orthogonality against the entire measurable L² subspace forces the actual
conditional expectation to vanish. Finite measure is needed only for the
bridge from the L² projection to the integrable conditional expectation.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.L2ConditionalZero

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : @Measure Ω m0}

/-- Orthogonality to every measurable L² test kills the actual L² conditional projection. -/
theorem condExpL2_eq_zero (hm : m ≤ m0) (X : Lp ℝ 2 μ)
    (horth : ∀ Z : Lp ℝ 2 μ, AEStronglyMeasurable[m] Z μ → inner ℝ Z X = 0) :
    (condExpL2 ℝ ℝ hm X).val = 0 := by
  let C : Lp ℝ 2 μ := (condExpL2 ℝ ℝ hm X).val
  have hC : AEStronglyMeasurable[m] C μ := aestronglyMeasurable_condExpL2 hm X
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    inner ℝ C C = inner ℝ X C := inner_condExpL2_eq_inner_fun hm X C hC
    _ = inner ℝ C X := real_inner_comm C X
    _ = 0 := horth C hC

/-- On a finite measure space, the integrable conditional expectation is zero
when all measurable L² tests have zero pairing. -/
theorem condExp_eq_zero [IsFiniteMeasure μ] (hm : m ≤ m0) (X : Lp ℝ 2 μ)
    (horth : ∀ Z : Lp ℝ 2 μ, AEStronglyMeasurable[m] Z μ → inner ℝ Z X = 0) :
    μ[(X : Ω → ℝ) | m] =ᵐ[μ] (fun _ ↦ 0) := by
  have hbridge := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn X (Lp.memLp X), condExpL2_eq_zero hm X horth] at hbridge
  exact hbridge.symm.trans (Lp.coeFn_zero ℝ 2 μ)

/-- Conditional expectation is identified by zero pairings of the residual
against every measurable L² test, with a measurable target class. -/
theorem condExp_eq_of_inner_sub_zero [IsFiniteMeasure μ] (hm : m ≤ m0)
    (X Y : Lp ℝ 2 μ) (hY : AEStronglyMeasurable[m] Y μ)
    (horth : ∀ Z : Lp ℝ 2 μ,
      AEStronglyMeasurable[m] Z μ → inner ℝ Z (X - Y) = 0) :
    μ[(X : Ω → ℝ) | m] =ᵐ[μ] (Y : Ω → ℝ) := by
  have hzero := condExp_eq_zero hm (X - Y) horth
  have hsub := condExp_sub (Lp.memLp X |>.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞)))
    (Lp.memLp Y |>.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))) m
  have hcongr := condExp_congr_ae (m := m) (Lp.coeFn_sub X Y)
  have hfix := condExp_of_aestronglyMeasurable' hm hY
    (Lp.memLp Y |>.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞)))
  filter_upwards [hzero, hcongr, hsub, hfix] with ω hz hc hs hy
  have h := hc.symm.trans hz
  rw [hs] at h
  simp only [Pi.sub_apply, hy] at h
  exact sub_eq_zero.mp h

end PAM.L2ConditionalZero
