module

public import PAM.PredictableRectangles

/-!
# Global approximation of finite-measure predictable sets

Finite-horizon predictable rectangle approximation extends to every predictable
set of finite product measure. The omitted initial slice is product null.
-/

@[expose] public section

open MeasureTheory Set MeasurableSpace Filter
open scoped NNReal ENNReal symmDiff Topology

namespace PAM.PredictableSetApproximation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite-measure predictable sets have product-measure tails tending to zero
outside the increasing bounded positive-time horizons. The intersection of the
tails is contained in the initial slice, whose product measure is zero. -/
theorem tendsto_tail (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set (ℝ≥0 × Ω)}
    (hs : MeasurableSet[𝓕.predictable] s)
    (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s < ∞) :
    Tendsto (fun n : ℕ ↦ (HilbertStepEnergy.timeMeasure.prod μ)
      (s \ (Ioc 0 (n : ℝ≥0) ×ˢ univ))) atTop (𝓝 0) := by
  let ν := HilbertStepEnergy.timeMeasure.prod μ
  let R (n : ℕ) := s \ (Ioc 0 (n : ℝ≥0) ×ˢ univ)
  have hm : ∀ n, NullMeasurableSet (R n) ν := fun n ↦
    (((PredictableHilbertLp.predictable_le 𝓕) _ hs).diff
      (measurableSet_Ioc.prod MeasurableSet.univ)).nullMeasurableSet
  have hanti : Antitone R := by
    intro i j hij
    exact sdiff_subset_sdiff_right (prod_mono
      (Ioc_subset_Ioc_right (by exact_mod_cast hij)) Subset.rfl)
  have hfinite : ∃ n, ν (R n) ≠ ∞ :=
    ⟨0, ne_top_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) hμs)⟩
  have hz : ν (⋂ n, R n) = 0 := by
    apply measure_mono_null (t := {0} ×ˢ (univ : Set Ω)) ?_
      (HilbertStepLp.initial_slice_null univ)
    intro p hp
    have hp' : ∀ n, p ∈ R n := mem_iInter.mp hp
    by_cases hp0 : p.1 = 0
    · simp [hp0]
    · obtain ⟨n, hn⟩ := exists_nat_ge p.1
      have := (hp' n).2
      exact False.elim (this ⟨⟨lt_of_le_of_ne bot_le (Ne.symm hp0), hn⟩, mem_univ _⟩)
  simpa only [hz, Function.comp_def, R, ν] using
    tendsto_measure_iInter_atTop hm hanti hfinite

/-- A finite-measure predictable set has finite-union predictable rectangle
approximations in the actual full product measure, with finite measure. -/
theorem exists_measure_symmDiff_lt
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : Set (ℝ≥0 × Ω)} (hs : MeasurableSet[𝓕.predictable] s)
    (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ∈ supClosure (PredictableRectangles.rectangles 𝓕),
      (HilbertStepEnergy.timeMeasure.prod μ) t < ∞ ∧
      (HilbertStepEnergy.timeMeasure.prod μ) (t ∆ s) < ε := by
  have hh : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨n, hn⟩ := ((tendsto_tail 𝓕 μ hs hμs).eventually
    (eventually_lt_nhds hh)).exists
  obtain ⟨t, ht, htH, hlt⟩ := PredictableRectangles.exists_horizon_measure_symmDiff_lt
    𝓕 μ (n : ℝ≥0) hs hh
  refine ⟨t, ht, ?_, ?_⟩
  · apply lt_of_le_of_lt (measure_mono htH)
    rw [Measure.prod_prod, HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
  · calc
      _ ≤ (HilbertStepEnergy.timeMeasure.prod μ)
            (t ∆ (s ∩ (Ioc 0 (n : ℝ≥0) ×ˢ univ))) +
          (HilbertStepEnergy.timeMeasure.prod μ)
            ((s ∩ (Ioc 0 (n : ℝ≥0) ×ˢ univ)) ∆ s) := measure_symmDiff_le _ _ _
      _ = (HilbertStepEnergy.timeMeasure.prod μ)
            (t ∆ (s ∩ (Ioc 0 (n : ℝ≥0) ×ˢ univ))) +
          (HilbertStepEnergy.timeMeasure.prod μ) (s \ (Ioc 0 (n : ℝ≥0) ×ˢ univ)) := by
        congr 2
        ext p
        simp only [mem_symmDiff, mem_inter_iff, Set.mem_sdiff]
        tauto
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hlt hn
      _ = ε := ENNReal.add_halves ε

/-- A constructed sequence of finite unions of predictable rectangles converges
in symmetric-difference measure to any finite-measure predictable set. -/
theorem exists_sequence
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : Set (ℝ≥0 × Ω)} (hs : MeasurableSet[𝓕.predictable] s)
    (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s < ∞) :
    ∃ t : ℕ → Set (ℝ≥0 × Ω),
      (∀ n, t n ∈ supClosure (PredictableRectangles.rectangles 𝓕)) ∧
      (∀ n, (HilbertStepEnergy.timeMeasure.prod μ) (t n) < ∞) ∧
      Tendsto (fun n ↦ (HilbertStepEnergy.timeMeasure.prod μ) (t n ∆ s)) atTop (𝓝 0) := by
  have hex (n : ℕ) := exists_measure_symmDiff_lt 𝓕 μ hs hμs
    (ε := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
  choose t ht hfinite hdiff using hex
  refine ⟨t, ht, hfinite, ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) (fun n ↦ (hdiff n).le)

end PAM.PredictableSetApproximation
