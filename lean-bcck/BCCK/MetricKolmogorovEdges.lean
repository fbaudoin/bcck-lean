module
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic


/-! # Finite-edge Markov bounds and the actual Borel–Cantelli conclusion

The hypotheses are the pinned actual Kolmogorov moment condition and finite
edge sets. Their moment bounds give genuine tail/union probabilities; scalar
summability then gives eventual simultaneous control on the SAME sample space.
No continuity or modification theorem is assumed or asserted here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace BCCK.MetricKolmogorovEdges
variable {T Ω E : Type*} [PseudoEMetricSpace T] [MeasurableSpace Ω]
  [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E}
  {p q : ℝ} {M : ℝ≥0}

theorem increment_tail (hX : IsKolmogorovProcess X P p q M) (s t : T)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    P {ω | (δ : ℝ≥0∞) ≤ edist (X s ω) (X t ω)} ≤
      (M : ℝ≥0∞) * edist s t ^ q / (δ : ℝ≥0∞) ^ p := by
  have hd : 0 < (δ : ℝ≥0∞) ^ p := ENNReal.rpow_pos (ENNReal.coe_pos.mpr hδ) ENNReal.coe_ne_top
  calc
    _ ≤ P {ω | (δ : ℝ≥0∞)^p ≤ edist (X s ω) (X t ω)^p} :=
      measure_mono (fun ω hω ↦ ENNReal.rpow_le_rpow hω hX.p_pos.le)
    _ ≤ (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) / (δ : ℝ≥0∞)^p :=
      meas_ge_le_lintegral_div (hX.measurable_edist.pow_const p).aemeasurable hd.ne'
        (ENNReal.rpow_ne_top_of_nonneg hX.p_pos.le ENNReal.coe_ne_top)
    _ ≤ _ := by gcongr; exact hX.kolmogorovCondition s t

def bad (X : T → Ω → E) (edges : Finset (T × T)) (δ : ℝ≥0) : Set Ω :=
  ⋃ e ∈ edges, {ω | (δ : ℝ≥0∞) ≤ edist (X e.1 ω) (X e.2 ω)}

theorem finite_edges_tail (hX : IsKolmogorovProcess X P p q M)
    (edges : Finset (T × T)) (r δ : ℝ≥0) (hδ : 0 < δ)
    (he : ∀ e ∈ edges, edist e.1 e.2 ≤ r) :
    P (bad X edges δ) ≤ (edges.card : ℝ≥0∞) *
      ((M : ℝ≥0∞) * (r : ℝ≥0∞)^q / (δ : ℝ≥0∞)^p) := by
  calc
    _ ≤ ∑ e ∈ edges, P {ω | (δ : ℝ≥0∞) ≤ edist (X e.1 ω) (X e.2 ω)} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ e ∈ edges, (M : ℝ≥0∞) * (r : ℝ≥0∞)^q / (δ : ℝ≥0∞)^p := by
      apply Finset.sum_le_sum
      intro e he'
      exact (increment_tail hX e.1 e.2 δ hδ).trans (by
        gcongr <;> first | exact hX.q_pos.le | exact he e he')
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem ae_eventually_edges (hX : IsKolmogorovProcess X P p q M)
    (edges : ℕ → Finset (T × T)) (r δ : ℕ → ℝ≥0) (hδ : ∀ n, 0 < δ n)
    (he : ∀ n e, e ∈ edges n → edist e.1 e.2 ≤ r n)
    (hs : (∑' n, (edges n).card * ((M : ℝ≥0∞) * (r n : ℝ≥0∞)^q /
      (δ n : ℝ≥0∞)^p)) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ e ∈ edges n,
      edist (X e.1 ω) (X e.2 ω) < (δ n : ℝ≥0∞) := by
  have hsum : (∑' n, P (bad X (edges n) (δ n))) ≠ ⊤ :=
    ne_top_of_le_ne_top hs (tsum_le_tsum (fun n =>
      finite_edges_tail hX (edges n) (r n) (δ n) (hδ n) (he n)))
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  intro e he'
  exact lt_of_not_ge (fun hh ↦ hn (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he', hh⟩⟩))

end BCCK.MetricKolmogorovEdges
