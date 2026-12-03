module

public import PAM.ExponentialWaiting
public import PAM.ArrivalClock

/-!
# A common nonexplosive clock from rate-one exponential waiting times

The arrival sequence is repaired on its proved null exceptional set, giving
strictly increasing, unbounded arrivals for every sample. Its actual gaps
retain the original exponential laws almost surely. Poisson count laws and
independence of clock increments are separate subsequent obligations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology Classical

noncomputable section

namespace PAM.ExponentialClock

/-- The unrepaired arrival sum of the original exponential coordinates. -/
def rawArrival (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, w i

/-- Every original arrival sum is measurable. -/
theorem measurable_rawArrival (n : ℕ) : Measurable (fun w ↦ rawArrival w n) := by
  unfold rawArrival
  fun_prop

/-- One countable measurable event carries positivity and all finite-horizon nonexplosion. -/
def good (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 < w n) ∧ ∀ m : ℕ, ∃ n, (m : ℝ) < rawArrival w n

/-- The common event is measurable without completing the clock probability space. -/
theorem measurableSet_good : MeasurableSet {w | good w} := by
  unfold good
  simpa only [ofPred_and, ofPred_forall, ofPred_exists] using
    (MeasurableSet.iInter fun n : ℕ ↦ measurableSet_lt (measurable_const (a := (0 : ℝ)))
    (measurable_pi_apply n)).inter (MeasurableSet.iInter fun m : ℕ ↦
      MeasurableSet.iUnion fun n : ℕ ↦
        measurableSet_lt (measurable_const (a := (m : ℝ))) (measurable_rawArrival n))

/-- The actual independent waiting sequence belongs to the common event almost surely. -/
theorem ae_good : ∀ᵐ w ∂ExponentialWaiting.law, good w := by
  filter_upwards [ExponentialWaiting.ae_positive, ExponentialWaiting.ae_arrivals_tendsto]
    with w hp ht
  refine ⟨hp, fun m ↦ ?_⟩
  exact (ht.eventually_gt_atTop (m : ℝ)).exists

/-- Original arrival sums are nonnegative on the good event. -/
theorem rawArrival_nonneg {w : ℕ → ℝ} (hw : good w) (n : ℕ) : 0 ≤ rawArrival w n :=
  Finset.sum_nonneg (fun i _ ↦ (hw.1 i).le)

/-- Original arrivals are strictly increasing on that event. -/
theorem strictMono_rawArrival {w : ℕ → ℝ} (hw : good w) : StrictMono (rawArrival w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simpa [rawArrival, Finset.sum_range_succ] using hw.1 n

/-- Actual nonnegative arrival times, repaired to the integer clock only on a null set. -/
def arrival (w : ℕ → ℝ) (n : ℕ) : ℝ≥0 :=
  if good w then (rawArrival w n).toNNReal else n

/-- Each repaired arrival time is measurable. -/
theorem measurable_arrival (n : ℕ) : Measurable (fun w ↦ arrival w n) :=
  Measurable.ite measurableSet_good (measurable_rawArrival n).real_toNNReal measurable_const

/-- The common clock starts at time zero for every sample. -/
theorem arrival_zero (w : ℕ → ℝ) : arrival w 0 = 0 := by
  simp [arrival, rawArrival]

/-- All actual arrival sequences are strictly increasing, including exceptional samples. -/
theorem strictMono_arrival (w : ℕ → ℝ) : StrictMono (arrival w) := by
  by_cases hw : good w
  · intro i j hij
    change (if good w then _ else _) < (if good w then _ else _)
    simp only [hw, ite_true]
    apply (NNReal.coe_lt_coe).mp
    simpa only [Real.coe_toNNReal _ (rawArrival_nonneg hw _)] using
      strictMono_rawArrival hw hij
  · intro i j hij
    simp only [arrival, hw, ite_false]
    exact_mod_cast hij

/-- Every bounded time interval contains only finitely many arrivals, simultaneously in time. -/
theorem unbounded (w : ℕ → ℝ) (t : ℝ≥0) : ∃ n, t < arrival w (n + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt t
  by_cases hw : good w
  · obtain ⟨n, hn⟩ := hw.2 m
    refine ⟨n, ?_⟩
    rw [arrival, ite_eq_left hw]
    apply (NNReal.coe_lt_coe).mp
    rw [Real.coe_toNNReal _ (rawArrival_nonneg hw _)]
    exact (show (t : ℝ) < m from hm).trans
      (hn.trans (strictMono_rawArrival hw (Nat.lt_succ_self n)))
  · refine ⟨m, ?_⟩
    simpa [arrival, hw] using hm.trans (show (m : ℝ≥0) < m + 1 by simp)

/-- The common finite counting process at every nonnegative time. -/
def count (t : ℝ≥0) (w : ℕ → ℝ) : ℕ :=
  ArrivalClock.count (arrival w) (unbounded w) t

/-- Joint measurability in time and in the original waiting sequence. -/
theorem measurable_count : Measurable (Function.uncurry count) :=
  ArrivalClock.measurable_count arrival unbounded measurable_arrival

/-- The process has exactly zero rings at its initial time, for every sample. -/
theorem count_zero (w : ℕ → ℝ) : count 0 w = 0 := by
  apply (ArrivalClock.count_eq_iff _ _ (arrival_zero w) (strictMono_arrival w) 0 0).mpr
  exact ⟨by simp [arrival_zero], by simpa [arrival_zero] using
    (strictMono_arrival w (Nat.zero_lt_succ 0))⟩

/-- Counts are nondecreasing along every common clock path. -/
theorem monotone_count (w : ℕ → ℝ) : Monotone (fun t ↦ count t w) :=
  ArrivalClock.monotone_count _ _ (arrival_zero w) (strictMono_arrival w)

/-- All actual interarrival lengths equal the original exponential coordinates on one event. -/
theorem ae_gap_eq : ∀ᵐ w ∂ExponentialWaiting.law, ∀ n,
    (arrival w (n + 1) : ℝ) - arrival w n = w n := by
  filter_upwards [ae_good] with w hw
  intro n
  simp only [arrival, hw, ite_true, Real.coe_toNNReal _ (rawArrival_nonneg hw _)]
  simp [rawArrival, Finset.sum_range_succ]

/-- Each actual gap has its checked rate-one exponential law. -/
theorem gap_hasLaw (n : ℕ) :
    HasLaw (fun w ↦ (arrival w (n + 1) : ℝ) - arrival w n)
      ExponentialWaiting.waitingLaw ExponentialWaiting.law :=
  (ExponentialWaiting.coordinate_hasLaw n).congr
    (ae_gap_eq.mono (fun _ hw ↦ hw n))

/-- All actual repaired clock gaps retain joint independence. -/
theorem independent_gaps : iIndepFun
    (fun n w ↦ (arrival w (n + 1) : ℝ) - arrival w n) ExponentialWaiting.law :=
  ExponentialWaiting.independent.congr (fun n ↦ ae_gap_eq.mono (fun _ hw ↦ (hw n).symm))

/-- The current count is exactly the index of the containing half-open arrival interval. -/
theorem count_eq_iff (t : ℝ≥0) (w : ℕ → ℝ) (n : ℕ) :
    count t w = n ↔ arrival w n ≤ t ∧ t < arrival w (n + 1) :=
  ArrivalClock.count_eq_iff _ _ (arrival_zero w) (strictMono_arrival w) t n

/-- The common clock's no-ring event has the exact rate-one probability. -/
theorem no_ring_real (t : ℝ≥0) :
    ExponentialWaiting.law.real {w | count t w = 0} = Real.exp (-(t : ℝ)) := by
  have he : {w | count t w = 0} =ᵐ[ExponentialWaiting.law]
      {w | (t : ℝ) < w 0} := by
    filter_upwards [ae_good] with w hw
    have h1 : (arrival w 1 : ℝ) = w 0 := by
      simp [arrival, hw, rawArrival, Real.coe_toNNReal _ (hw.1 0).le]
    apply propext
    simp only [count_eq_iff, arrival_zero, zero_le, true_and]
    rw [← h1]
    exact NNReal.coe_lt_coe.symm
  have hm := congrArg ENNReal.toReal (measure_congr he)
  exact hm.trans (ExponentialWaiting.coordinate_real_tail 0 t t.2)

end PAM.ExponentialClock
