module
public import BCCK.GaussianMehlerPositivity
public import PAM.GaussianMultiaffine
/-! # Exact zero events of conditional finite Gaussian block mixing

Literal mixing on the existing recursive independent standard Gaussian product
has the same nonnegative-integral zero event for every retained finite block.
This remains true after averaging an arbitrary remaining measure, including
infinite values and the empty block. No infinite conditional-law equivalence,
countable tail-event representation, or full-noise damping identity is assumed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.GaussianFiniteBlockZero
/-- The existing finite recursive real coordinate product, including Unit at order zero. -/
abbrev Space := PAM.GaussianMultiaffine.Space
/-- Its actual independent standard Gaussian law. -/
abbrev law := PAM.GaussianMultiaffine.law

/-- Literal componentwise Mehler mixing of a retained finite block and its copy. -/
def mix (a : ℝ) : (n : ℕ) → Space n → Space n → Space n
  | 0, _, _ => ()
  | n+1, x, z => (mix a n x.1 z.1, a*x.2 + Real.sqrt (1-a^2)*z.2)

/-- The literal finite block mixture is measurable for every fixed retained block. -/
theorem measurable_mix (a : ℝ) (n : ℕ) (x : Space n) : Measurable (mix a n x) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((ih x.1).comp measurable_fst).prodMk (by fun_prop)

/-- Every finite independent Gaussian block has the same conditional zero event,
including the empty block, for all nonnegative extended inputs. -/
theorem lintegral_mix_eq_zero_iff (a : ℝ) (ha : |a| < 1) (n : ℕ)
    (x : Space n) (f : Space n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (mix a n x z) ∂law n) = 0 ↔ (∫⁻ z, f z ∂law n) = 0 := by
  induction n with
  | zero =>
    cases x
    simp [mix, law, PAM.GaussianMultiaffine.law]
  | succ n ih =>
    change Measurable (f : Space n × ℝ → ℝ≥0∞) at hf
    have hl : Measurable (fun z : Space n × ℝ ↦
        f (mix a n x.1 z.1, a*x.2 + Real.sqrt (1-a^2)*z.2)) :=
      hf.comp (((measurable_mix a n x.1).comp measurable_fst).prodMk (by fun_prop))
    have hg : Measurable (fun y : Space n ↦
        ∫⁻ z, f (y, a*x.2 + Real.sqrt (1-a^2)*z) ∂gaussianReal 0 1) :=
      (hf.comp (show Measurable (fun q : Space n × ℝ ↦
        (q.1, a*x.2 + Real.sqrt (1-a^2)*q.2)) by fun_prop)).lintegral_prod_right'
    change (∫⁻ z : Space n × ℝ,
      f (mix a n x.1 z.1, a*x.2 + Real.sqrt (1-a^2)*z.2)
        ∂(law n).prod (gaussianReal 0 1)) = 0 ↔
      (∫⁻ z : Space n × ℝ, f z ∂(law n).prod (gaussianReal 0 1)) = 0
    rw [lintegral_prod _ hl.aemeasurable, lintegral_prod _ hf.aemeasurable]
    exact (ih x.1 _ hg).trans
      (GaussianMehlerPositivity.lintegral_tail_zero_iff (law n) a x.2 ha
        (fun q : ℝ × Space n ↦ f (q.2, q.1)) (hf.comp measurable_swap))

/-- The actual finite-block conditional integral is positive exactly when the original is. -/
theorem lintegral_mix_pos_iff (a : ℝ) (ha : |a| < 1) (n : ℕ)
    (x : Space n) (f : Space n → ℝ≥0∞) (hf : Measurable f) :
    0 < (∫⁻ z, f (mix a n x z) ∂law n) ↔ 0 < (∫⁻ z, f z ∂law n) := by
  simpa only [pos_iff_ne_zero] using not_congr (lintegral_mix_eq_zero_iff a ha n x f hf)

/-- An arbitrary remaining-coordinate average preserves the finite-block zero criterion. -/
theorem lintegral_tail_zero_iff {B : Type*} [MeasurableSpace B] (ν : Measure B)
    (a : ℝ) (ha : |a| < 1) (n : ℕ) (x : Space n)
    (f : Space n × B → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, ∫⁻ z, f (mix a n x z, b) ∂law n ∂ν) = 0 ↔
      (∫⁻ b, ∫⁻ z, f (z, b) ∂law n ∂ν) = 0 := by
  have hl : Measurable (fun b : B ↦ ∫⁻ z, f (mix a n x z, b) ∂law n) :=
    (hf.comp (((measurable_mix a n x).comp measurable_snd).prodMk
      measurable_fst)).lintegral_prod_right'
  have hr : Measurable (fun b : B ↦ ∫⁻ z, f (z, b) ∂law n) :=
    (hf.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_eq_zero_iff hl, lintegral_eq_zero_iff hr]
  apply Filter.eventually_congr
  apply Eventually.of_forall
  intro b
  exact lintegral_mix_eq_zero_iff a ha n x (fun z ↦ f (z, b))
    (hf.comp measurable_prodMk_right)

end BCCK.GaussianFiniteBlockZero
