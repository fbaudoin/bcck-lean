module

public import PAM.ExponentialClock

/-!
# Prefix and tail laws of the actual exponential waiting sequence

The finite prefix and untouched infinite tail have their proved product law.
Splitting off the first gap therefore gives an actual integral disintegration,
not a new independence or renewal hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators Classical

noncomputable section

namespace PAM.ExponentialSequence

/-- The untouched waiting sequence after n coordinates. -/
def shift (n : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ := w (n + k)

/-- Each deterministic tail map is measurable. -/
theorem measurable_shift (n : ℕ) : Measurable (shift n) := by
  apply measurable_pi_iff.mpr
  intro k
  exact measurable_pi_apply (n + k)

/-- Every untouched tail has the original full independent waiting-sequence law. -/
theorem shift_hasLaw (n : ℕ) :
    HasLaw (shift n) ExponentialWaiting.law ExponentialWaiting.law := by
  exact (ExponentialWaiting.independent.precomp
    (fun i j h ↦ Nat.add_left_cancel h)).hasLaw_infinitePi
    (fun k ↦ ExponentialWaiting.coordinate_hasLaw (n + k)) (measurable_shift n).aemeasurable

/-- The original finite waiting prefix. -/
def initialSegment (n : ℕ) (w : ℕ → ℝ) (i : Fin n) : ℝ := w i

/-- Prefixes and their whole untouched tails are independent. -/
theorem prefix_indep_shift (n : ℕ) :
    IndepFun (initialSegment n) (shift n) ExponentialWaiting.law := by
  have h := ExponentialWaiting.independent.indepFun_set (Iio n) (Ici n)
    (by
      apply disjoint_left.mpr
      intro k hi ht
      exact (not_lt_of_ge (show n ≤ k from ht)) (show k < n from hi))
    (fun i ↦ measurable_pi_apply i)
  exact h.comp (φ := fun p (i : Fin n) ↦ p ⟨i, i.isLt⟩)
    (ψ := fun p k ↦ p ⟨n + k, Nat.le_add_right n k⟩) (by fun_prop) (by fun_prop)

/-- The finite prefix has its actual finite product exponential law. -/
theorem prefix_hasLaw (n : ℕ) : HasLaw (initialSegment n)
    (Measure.pi (fun _ : Fin n ↦ ExponentialWaiting.waitingLaw)) ExponentialWaiting.law :=
  (ExponentialWaiting.independent.precomp Fin.val_injective).hasLaw_pi
    (fun i ↦ ExponentialWaiting.coordinate_hasLaw i)

/-- The full prefix/tail joint law is an actual product, also for the empty prefix. -/
theorem prefix_shift_hasLaw (n : ℕ) :
    HasLaw (fun w ↦ (initialSegment n w, shift n w))
      ((Measure.pi (fun _ : Fin n ↦ ExponentialWaiting.waitingLaw)).prod ExponentialWaiting.law)
      ExponentialWaiting.law :=
  (prefix_indep_shift n).hasLaw_prod (prefix_hasLaw n) (shift_hasLaw n)

/-- The first waiting time is independent of the entire subsequent sequence. -/
theorem head_indep_tail : IndepFun (fun w : ℕ → ℝ ↦ w 0) (shift 1)
    ExponentialWaiting.law := by
  have hm : Measurable (fun p : Fin 1 → ℝ ↦ p 0) := measurable_pi_apply 0
  exact (prefix_indep_shift 1).comp hm (measurable_id (α := ℕ → ℝ))

/-- The first-gap/tail joint law is the original exponential law times the original sequence law. -/
theorem head_tail_hasLaw : HasLaw (fun w : ℕ → ℝ ↦ (w 0, shift 1 w))
    (ExponentialWaiting.waitingLaw.prod ExponentialWaiting.law) ExponentialWaiting.law :=
  head_indep_tail.hasLaw_prod (ExponentialWaiting.coordinate_hasLaw 0) (shift_hasLaw 1)

/-- Reconstructing a waiting sequence from its first gap and tail. -/
def prepend (r : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => r
  | k + 1 => v k

/-- The reconstruction is measurable on the actual first-gap/tail product space. -/
theorem measurable_prepend : Measurable (fun p : ℝ × (ℕ → ℝ) ↦ prepend p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro k
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

/-- Splitting and reconstructing a sequence changes none of its coordinates. -/
theorem prepend_head_tail (w : ℕ → ℝ) : prepend (w 0) (shift 1 w) = w := by
  funext k
  cases k <;> simp [prepend, shift, Nat.add_comm]

/-- The actual waiting-sequence integral disintegrates into first gap and independent tail. -/
theorem integral_prepend (F : (ℕ → ℝ) → ℝ) (hF : Measurable F) :
    (∫ w, F w ∂ExponentialWaiting.law) =
      ∫ p : ℝ × (ℕ → ℝ), F (prepend p.1 p.2)
        ∂ExponentialWaiting.waitingLaw.prod ExponentialWaiting.law := by
  have h := head_tail_hasLaw.integral_comp
    (f := fun p : ℝ × (ℕ → ℝ) ↦ F (prepend p.1 p.2))
    (hF.comp measurable_prepend).aestronglyMeasurable
  simpa only [Function.comp_def, prepend_head_tail] using h

end PAM.ExponentialSequence
