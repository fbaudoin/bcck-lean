module

public import BCCK.BallKilledLaw
public import BCCK.HeatTransitionExpectation

/-! # The actual killed path measure is dominated by the original heat row

Restriction and pushforward of the genuine original-law completion give domination
by the original time marginal. The literal original transition-density law then
identifies that marginal with the original heat row. Extended nonnegative
integrals retain the bound, with no killed symmetry or completeness premise.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.BallKilledDomination
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X]
  [mΩ : MeasurableSpace Ω]

theorem law_le_marginal (Q : Measure Ω) (B : ℝ≥0 → Ω → X)
    (hB : ∀ t, Measurable (B t)) (z : X) (R : ℝ) (t : ℝ≥0) :
    BallKilledLaw.law Q B z R t ≤ Q.map (B t) := by
  have hforget := PAM.ProbabilityCompletion.measurable_forget Q
  calc
    _ ≤ Q.completion.map (fun ω ↦ B t (PAM.ProbabilityCompletion.forget Q ω)) :=
      Measure.map_mono Measure.restrict_le_self ((hB t).comp hforget)
    _ = _ := by
      change Q.completion.map (B t ∘ PAM.ProbabilityCompletion.forget Q) = _
      rw [← Measure.map_map (hB t) hforget,
        (PAM.ProbabilityCompletion.measurePreserving_forget Q).map_eq]

theorem law_le_heat (μ : Measure X) (p : ℝ → X → X → ℝ)
    (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (B : ℝ≥0 → Ω → X) (hB : ∀ t, Measurable (B t))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ A : Set X, MeasurableSet A →
      (P x).real (B t ⁻¹' A) = ∫ v in A, p t x v ∂μ)
    (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X) :
    BallKilledLaw.law (P x) B z R t ≤ HeatL2Operator.rowMeasure μ (p t) x := by
  rw [← HeatTransitionExpectation.law_eq μ (P x) (B t) (hB t) (p t)
    (hn t (NNReal.coe_pos.mpr ht)) x (hlaw t ht x)]
  exact law_le_marginal (P x) B hB z R t

theorem lintegral_le_heat (μ : Measure X) (p : ℝ → X → X → ℝ)
    (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (B : ℝ≥0 → Ω → X) (hB : ∀ t, Measurable (B t))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ A : Set X, MeasurableSet A →
      (P x).real (B t ⁻¹' A) = ∫ v in A, p t x v ∂μ)
    (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X) (f : X → ℝ≥0∞) :
    (∫⁻ v, f v ∂BallKilledLaw.law (P x) B z R t) ≤
      ∫⁻ v, f v ∂HeatL2Operator.rowMeasure μ (p t) x :=
  lintegral_mono' (law_le_heat μ p P B hB hn hlaw z R t ht x) le_rfl

end BCCK.BallKilledDomination
