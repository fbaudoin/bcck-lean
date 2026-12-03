module

public import PAM.PredictableFieldLimitField
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Actual predictable sums of square-integrable scalar fields

Summable L² norms identify the pointwise scalar series with the L² series
separately at every time. A locally uniform norm-sum bound gives the original
uniform finite-horizon second-moment class. The hypotheses here concern the
increments; a Picard construction must prove those bounds for its increments.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.PredictableFieldLimit

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ) (u : ℕ → MildSolution.Field N)

/-- The actual scalar pointwise series of predictable field increments. -/
def seriesValue : ℝ≥0 → V → Ω → ℝ := fun t x ω ↦ ∑' n, (u n).value t x ω

/-- The scalar series remains strongly predictable for each physical vertex. -/
theorem stronglyPredictable_seriesValue (x : V) :
    IsStronglyPredictable (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (fun t ω ↦ seriesValue N u t x ω) := by
  let : MeasurableSpace (ℝ≥0 × Ω) :=
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ).predictable
  exact StronglyMeasurable.tsum (fun n ↦ (u n).predictable x)

/-- Summable L² increments identify the scalar series with the unconditional L² sum at each time. -/
theorem seriesValue_ae_eq (hsum : ∀ t x, Summable (fun n ↦ ‖(u n).sectionLp t x‖))
    (t : ℝ≥0) (x : V) :
    seriesValue N u t x =ᵐ[μ] (∑' n, (u n).sectionLp t x : Lp ℝ 2 μ) := by
  have hnorm : (∑' n, ‖(u n).sectionLp t x‖ₑ) ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (hsum t x)
  have hs : ∀ᵐ ω ∂μ, ∀ n : ℕ, (u n).sectionLp t x ω = (u n).value t x ω :=
    ae_all_iff.mpr (fun n ↦ (u n).sectionLp_ae_eq t x)
  filter_upwards [Lp.coeFn_tsum hnorm, hs] with ω hω hsω
  exact (tsum_congr (fun n ↦ (hsω n).symm)).trans hω.symm

variable (hsum : ∀ t x, Summable (fun n ↦ ‖(u n).sectionLp t x‖))
variable (hbound : ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧
  ∀ t : ℝ≥0, t ≤ T → ∀ x, (∑' n, ‖(u n).sectionLp t x‖) ≤ C)

/-- A predictable scalar field constructed from increments with summable L² norms. -/
def fieldSeries : MildSolution.Field N where
  value := seriesValue N u
  predictable := stronglyPredictable_seriesValue N u
  sectionL2 t x := (memLp_congr_ae (seriesValue_ae_eq N u hsum t x)).mpr (Lp.memLp _)
  momentBound T := by
    rcases hbound T with ⟨C, hC, hb⟩
    refine ⟨C ^ 2, sq_nonneg C, fun t ht x ↦ ?_⟩
    calc
      (∫ ω, (seriesValue N u t x ω) ^ 2 ∂μ) =
          ∫ ω, ((∑' n, (u n).sectionLp t x : Lp ℝ 2 μ) ω) ^ 2 ∂μ :=
        integral_congr_ae ((seriesValue_ae_eq N u hsum t x).fun_comp
          (fun a : ℝ ↦ a ^ 2))
      _ = ‖(∑' n, (u n).sectionLp t x : Lp ℝ 2 μ)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
        simp only [pow_two]
      _ ≤ C ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) ?_
        exact (norm_tsum_le_tsum_norm (hsum t x)).trans (hb t ht x)

/-- Every constructed scalar section retains the original L² series almost everywhere. -/
theorem fieldSeries_value_ae_eq (t : ℝ≥0) (x : V) :
    (fieldSeries N u hsum hbound).value t x =ᵐ[μ]
      (∑' n, (u n).sectionLp t x : Lp ℝ 2 μ) := seriesValue_ae_eq N u hsum t x

/-- Repackaging the constructed predictable scalar series gives exactly the L² sum. -/
theorem fieldSeries_sectionLp_eq (t : ℝ≥0) (x : V) :
    (fieldSeries N u hsum hbound).sectionLp t x = ∑' n, (u n).sectionLp t x := by
  apply Lp.ext
  exact ((fieldSeries N u hsum hbound).sectionLp_ae_eq t x).trans
    (fieldSeries_value_ae_eq N u hsum hbound t x)

/-- Exact second moments of the actual scalar predictable series. -/
theorem fieldSeries_secondMoment (t : ℝ≥0) (x : V) :
    (∫ ω, ((fieldSeries N u hsum hbound).value t x ω) ^ 2 ∂μ) =
      ‖(∑' n, (u n).sectionLp t x : Lp ℝ 2 μ)‖ ^ 2 := by
  calc
    _ = ∫ ω, ((∑' n, (u n).sectionLp t x : Lp ℝ 2 μ) ω) ^ 2 ∂μ := integral_congr_ae
      ((fieldSeries_value_ae_eq N u hsum hbound t x).fun_comp (fun a : ℝ ↦ a ^ 2))
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
      simp only [pow_two]

end PAM.PredictableFieldLimit
