module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Products of random variables with all finite moments

Doubled-exponent Hölder proves product membership without independence or Gaussian assumptions.
There is no uniform norm estimate across moment orders in this module.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace PAM.FiniteMomentProducts

/-- The doubled-exponent Hölder relation, including exponent zero. -/
theorem holderTriple_double (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := by
  constructor
  rw [ENNReal.mul_inv, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel, one_mul]
  all_goals norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- All-finite-moment membership is closed under products without an independence assumption. -/
theorem memLp_mul {f g : Ω → ℝ}
    (hf : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp f p μ)
    (hg : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp g p μ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (f * g) p μ := by
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_double p
  exact (hf (2 * p) (ENNReal.mul_ne_top (by norm_num) hp)).mul
    (hg (2 * p) (ENNReal.mul_ne_top (by norm_num) hp))

end PAM.FiniteMomentProducts
