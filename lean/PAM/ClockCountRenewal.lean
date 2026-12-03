module

public import PAM.ExponentialRenewal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Renewal equation for the distribution of the actual common count

The count probabilities below are probabilities of the already constructed
clock. Their renewal equation follows from its first-gap decomposition and
the proved product law of the first exponential gap and untouched tail.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical

noncomputable section

namespace PAM.ClockCountRenewal

/-- The actual probability that the common clock has counted exactly n rings. -/
def mass (t : ℝ≥0) (n : ℕ) : ℝ :=
  ExponentialWaiting.law.real {w | ExponentialClock.count t w = n}

/-- Every exact-count event is measurable. -/
theorem measurableSet_count (t : ℝ≥0) (n : ℕ) :
    MeasurableSet {w | ExponentialClock.count t w = n} :=
  (ExponentialClock.measurable_count.comp (measurable_const.prodMk measurable_id))
    (measurableSet_singleton n)

/-- Count probabilities can be integrated as bounded measurable indicators. -/
theorem mass_eq_integral (t : ℝ≥0) (n : ℕ) :
    mass t n = ∫ w, {v | ExponentialClock.count t v = n}.indicator (1 : (ℕ → ℝ) → ℝ) w
      ∂ExponentialWaiting.law :=
  (integral_indicator_one (measurableSet_count t n)).symm

/-- The actual zero-count probability has the exponential survival value. -/
theorem mass_zero (t : ℝ≥0) : mass t 0 = Real.exp (-(t : ℝ)) :=
  ExponentialClock.no_ring_real t

/-- A single rate-one waiting time is strictly positive almost surely. -/
theorem ae_waiting_positive : ∀ᵐ r ∂ExponentialWaiting.waitingLaw, 0 < r := by
  have h := ExponentialWaiting.coordinate_hasLaw 0
  exact (h.ae_iff (measurableSet_setOfPred.mp
    (measurableSet_lt measurable_const measurable_id))).mp
    (ExponentialWaiting.ae_positive.mono fun w hw ↦ hw 0)

/-- Integrating out the untouched tail gives the exact conditional renewal probability. -/
theorem integral_tail (r : ℝ) (hr : 0 < r) (t : ℝ≥0) (n : ℕ) :
    (∫ v, {w | ExponentialClock.count t w = n + 1}.indicator (1 : (ℕ → ℝ) → ℝ)
      (ExponentialSequence.prepend r v) ∂ExponentialWaiting.law) =
      (Ioc (0 : ℝ) (t : ℝ)).indicator (fun a ↦ mass (t - a.toNNReal) n) r := by
  by_cases ht : r ≤ t
  · rw [indicator_of_mem (show r ∈ Ioc (0 : ℝ) (t : ℝ) from ⟨hr, ht⟩), mass_eq_integral]
    apply integral_congr_ae
    filter_upwards [ExponentialClock.ae_good] with v hv
    simp only [Set.indicator, mem_ofPred_eq, Pi.one_apply,
      ExponentialRenewal.count_prepend_eq_succ_iff hr hv, ht, true_and]
  · rw [indicator_of_notMem (show r ∉ Ioc (0 : ℝ) (t : ℝ) from fun h ↦ ht h.2)]
    apply integral_eq_zero_of_ae
    filter_upwards [ExponentialClock.ae_good] with v hv
    simp [ExponentialRenewal.count_prepend_eq_succ_iff hr hv, ht]

/-- The actual positive-count probabilities satisfy the exponential renewal equation. -/
theorem mass_succ (t : ℝ≥0) (n : ℕ) :
    mass t (n + 1) = ∫ r in Ioc (0 : ℝ) (t : ℝ), mass (t - r.toNNReal) n
      ∂ExponentialWaiting.waitingLaw := by
  let F := {w | ExponentialClock.count t w = n + 1}.indicator (1 : (ℕ → ℝ) → ℝ)
  have hF : Measurable F := measurable_const.indicator (measurableSet_count t (n + 1))
  have hI : Integrable (fun p : ℝ × (ℕ → ℝ) ↦ F (ExponentialSequence.prepend p.1 p.2))
      (ExponentialWaiting.waitingLaw.prod ExponentialWaiting.law) := by
    exact (integrable_const (1 : ℝ)).indicator
      ((measurableSet_count t (n + 1)).preimage ExponentialSequence.measurable_prepend)
  rw [mass_eq_integral, ExponentialSequence.integral_prepend _ hF, integral_prod _ hI,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_waiting_positive] with r hr
  exact integral_tail r hr t n

/-- On a positive finite interval the waiting measure has density exp(-r). -/
theorem integral_waiting_Ioc (t : ℝ≥0) (f : ℝ → ℝ) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), f r ∂ExponentialWaiting.waitingLaw) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), Real.exp (-r) * f r := by
  change (∫ r in Ioc (0 : ℝ) (t : ℝ), f r
    ∂volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hf : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (t : ℝ)), exponentialPDF 1 r < ⊤ :=
    ae_of_all _ fun r ↦ ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm hf _ measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp [exponentialPDF_of_nonneg hr.1.le, Real.exp_nonneg]

end PAM.ClockCountRenewal
