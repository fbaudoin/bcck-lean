module

public import PAM.LpMomentComparison
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Concavity and subadditivity for nonnegative moments below one

These are measure-theoretic inequalities independent of a graph, a covariance,
or a stochastic equation. Integrability is established before Jensen or finite sums.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PAM.SmallOrderMoments

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An integrable nonnegative variable has every smaller positive moment. -/
theorem integrable_rpow {X : Ω → ℝ} (hX : Integrable X μ) (hn : ∀ ω, 0 ≤ X ω)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : Integrable (fun ω ↦ X ω ^ p) μ := by
  have h : MemLp X (ENNReal.ofReal p) μ := (memLp_one_iff_integrable.mpr hX).mono_exponent
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1)
  simpa only [abs_of_nonneg (hn _)] using LpMomentComparison.integrable_abs_rpow hp h

/-- Jensen's concavity bound, with actual finite small-order moments. -/
theorem moment_le_mean_rpow {X : Ω → ℝ} (hX : Integrable X μ) (hn : ∀ ω, 0 ≤ X ω)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫ ω, X ω ^ p ∂μ) ≤ (∫ ω, X ω ∂μ) ^ p := by
  exact (Real.concaveOn_rpow hp.le hp1).le_map_integral
    (continuous_id.rpow_const (fun _ ↦ Or.inr hp.le)).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall hn) hX (integrable_rpow hX hn hp hp1)

omit [IsProbabilityMeasure μ] in
/-- The finite nonnegative sum inequality used instead of the independent-pair argument. -/
theorem sum_rpow_le (D : Finset I) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ D, a i) ^ p ≤ ∑ i ∈ D, a i ^ p := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | @insert i D hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (ha i) (Finset.sum_nonneg (fun j _ ↦ ha j))
      hp.le hp1).trans (add_le_add_right ih _)

omit [IsProbabilityMeasure μ] in
/-- Finite small-order moment sums require no independence. -/
theorem integral_sum_rpow_le (D : Finset I) (X : I → Ω → ℝ) (hn : ∀ i ω, 0 ≤ X i ω)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hi : ∀ i, Integrable (fun ω ↦ X i ω ^ p) μ)
    (hs : Integrable (fun ω ↦ (∑ i ∈ D, X i ω) ^ p) μ) :
    (∫ ω, (∑ i ∈ D, X i ω) ^ p ∂μ) ≤ ∑ i ∈ D, ∫ ω, X i ω ^ p ∂μ := by
  rw [← integral_finsetSum D (fun i _ ↦ hi i)]
  exact integral_mono hs (integrable_finsetSum D (fun i _ ↦ hi i))
    (fun ω ↦ sum_rpow_le D (fun i ↦ X i ω) (fun i ↦ hn i ω) hp hp1)

end PAM.SmallOrderMoments
