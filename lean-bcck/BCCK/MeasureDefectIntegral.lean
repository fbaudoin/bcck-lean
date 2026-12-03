module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Sub
/-!
# A bounded integral difference is controlled by actual lost probability mass

The genuine positive measure difference H-K is used after proving K≤H and
finiteness. Its Bochner integral equals the difference of the two integrals.
The estimate uses the literal extended mass deficit; no signed measure target,
probability normalization of K, or finite-density assumption is supplied.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.MeasureDefectIntegral
variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual integral difference is bounded by the observable norm and lost mass. -/
theorem norm_sub_integral_le (H K : Measure X) [IsProbabilityMeasure H]
    (hKH : K ≤ H) (f : X → E) (hf : StronglyMeasurable f)
    (M : ℝ) (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖(∫ x, f x ∂H) - ∫ x, f x ∂K‖ ≤ M * (1 - K univ).toReal := by
  let : IsFiniteMeasure K := isFiniteMeasure_of_le H hKH
  let : IsFiniteMeasure (H-K) := isFiniteMeasure_of_le H Measure.sub_le
  have hK : Integrable f K := Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall hb)
  have hD : Integrable f (H-K) := Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall hb)
  have hsum := Measure.sub_add_cancel_of_le hKH
  have he : (∫ x, f x ∂H) = (∫ x, f x ∂(H-K)) + ∫ x, f x ∂K := by
    calc
      _ = ∫ x, f x ∂(H-K+K) := congrArg (fun ν : Measure X ↦ ∫ x, f x ∂ν) hsum.symm
      _ = _ := integral_add_measure hD hK
  rw [he,add_sub_cancel_right]
  have hn := norm_integral_le_of_norm_le_const (μ := H-K) (Eventually.of_forall hb)
  simpa only [measureReal_def,Measure.sub_apply MeasurableSet.univ hKH,measure_univ] using hn
/-- A finite extended mass estimate gives the corresponding ordinary norm bound. -/
theorem norm_sub_integral_le_of_le_ofReal (H K : Measure X) [IsProbabilityMeasure H]
    (hKH : K ≤ H) (f : X → E) (hf : StronglyMeasurable f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M)
    (b : ℝ) (hb0 : 0 ≤ b) (hdef : 1 - K univ ≤ ENNReal.ofReal b) :
    ‖(∫ x, f x ∂H) - ∫ x, f x ∂K‖ ≤ M * b :=
  (norm_sub_integral_le H K hKH f hf M hb).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hb0 hdef) hM)
end BCCK.MeasureDefectIntegral
