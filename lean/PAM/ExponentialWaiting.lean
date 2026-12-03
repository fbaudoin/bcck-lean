module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Independent rate-one waiting times and nonexplosion

An actual infinite product of exponential laws supplies the common waiting
sequence. The second Borel--Cantelli lemma proves divergence of its arrival
sums on one event, before any counting process is defined.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

namespace PAM.ExponentialWaiting

/-- The exponential waiting-time distribution with the original clock rate one. -/
def waitingLaw : Measure ℝ := expMeasure 1

/-- A rate-one waiting time has total mass one. -/
instance waitingLaw_isProbability : IsProbabilityMeasure waitingLaw :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- One common probability space for all waiting times. -/
def law : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ waitingLaw)

/-- The infinite waiting sequence is an actual probability space. -/
instance law_isProbability : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ waitingLaw)))

/-- Every coordinate has the original rate-one exponential distribution. -/
theorem coordinate_hasLaw (n : ℕ) : HasLaw (fun w : ℕ → ℝ ↦ w n) waitingLaw law :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ waitingLaw) n).hasLaw

/-- All waiting times are jointly independent, not merely pairwise independent. -/
theorem independent : iIndepFun (fun n (w : ℕ → ℝ) ↦ w n) law :=
  iIndepFun_infinitePi (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)

/-- The exact rate-one survival probability on the nonnegative half-line. -/
theorem waitingLaw_real_Ioi (t : ℝ) (ht : 0 ≤ t) :
    waitingLaw.real (Ioi t) = Real.exp (-t) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← compl_Iic, measureReal_compl measurableSet_Iic,
    ← cdf_eq_real, waitingLaw, cdf_expMeasure_eq zero_lt_one, ite_eq_left ht]
  simp

/-- Survival of every coordinate has its exact exponential probability. -/
theorem coordinate_real_tail (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    law.real {w | t < w n} = Real.exp (-t) := by
  have he := congrArg (fun μ : Measure ℝ ↦ μ.real (Ioi t)) (coordinate_hasLaw n).map_eq
  rw [measureReal_def, Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi] at he
  exact he.trans (waitingLaw_real_Ioi t ht)

/-- Strict positivity of every waiting time holds on a single common event. -/
theorem ae_positive : ∀ᵐ w ∂law, ∀ n, 0 < w n := by
  apply ae_all_iff.mpr
  intro n
  apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const
    (measurable_pi_apply n))).mpr
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [measureReal_def] using coordinate_real_tail n 0 le_rfl

/-- Large waiting times occur infinitely often on the actual product space. -/
theorem ae_frequently_large : ∀ᵐ w ∂law, ∃ᶠ n in atTop, 1 < w n := by
  let s : ℕ → Set (ℕ → ℝ) := fun n ↦ {w | 1 < w n}
  have hm (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_lt measurable_const (measurable_pi_apply n)
  have hi : iIndepSet s law := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    intro S
    exact independent.meas_biInter (fun n _ ↦
      measurableSet_Ioi.preimage (comap_measurable (fun w : ℕ → ℝ ↦ w n)))
  have hs (n : ℕ) : law (s n) = law (s 0) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (coordinate_real_tail n 1 zero_le_one).trans
      (coordinate_real_tail 0 1 zero_le_one).symm
  have hz : law (s 0) ≠ 0 := by
    intro h
    have he := coordinate_real_tail 0 1 zero_le_one
    change (law (s 0)).toReal = _ at he
    rw [h, ENNReal.toReal_zero] at he
    exact (Real.exp_pos _).ne' he.symm
  have hsum : ∑' n, law (s n) = ∞ := by
    simp_rw [hs]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hz
  have hbc := measure_limsup_eq_one hm hi hsum
  have ha := (mem_ae_iff_prob_eq_one (by
    simp only [limsup_eq_iInf_iSup_of_nat, iSup_eq_iUnion, iInf_eq_iInter]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ hm _)).mpr hbc
  filter_upwards [ha] with w hw
  exact mem_limsup_iff_frequently_mem.mp hw

/-- Arrival sums diverge almost surely, proving nonexplosion without a target-law premise. -/
theorem ae_arrivals_tendsto : ∀ᵐ w ∂law,
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, w i) atTop atTop := by
  filter_upwards [ae_positive, ae_frequently_large] with w hp hf
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n ↦ (hp n).le)).mp
  intro hs
  have he := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  exact (hf.and_eventually he).exists.elim (fun _ h ↦ (not_lt_of_ge h.2.le) h.1)

end PAM.ExponentialWaiting
