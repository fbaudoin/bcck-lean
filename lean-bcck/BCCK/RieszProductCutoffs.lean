module
public import BCCK.RieszBoundedTests
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Genuine admissible cutoffs for the original positive-order Riesz factor

Original bounded integrable tests give actual admissible finite-measure
indicators. Original sigma-finite spanning sets then give the exhaustive
admissible cutoffs needed by full product-covariance density, without a
new geometric or finite-total-measure premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.RieszProductCutoffs
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r)

include hp hn hmass r C hu hsym hCK hγ h2γr

/-- Every measurable finite-measure indicator belongs to the ORIGINAL full Riesz test class. -/
theorem admissible_indicator (s : Set X) (hs : MeasurableSet s) (hfin : μ s ≠ ∞) :
    AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) (s.indicator (fun _ ↦ (1 : ℝ))) := by
  apply RieszBoundedTests.mem_testSpace μ p hp hn hmass r C hu γ hγ h2γr hsym hCK
    (measurable_const.indicator hs)
  · exact (integrable_indicator_iff hs).2
      (integrableOn_const (μ := μ) (s := s) (C := (1 : ℝ)) hfin)
  · exact memLp_indicator_const ∞ hs.nullMeasurableSet (1 : ℝ) (Or.inr hfin)

/-- The actual original sigma-finite cutoffs are genuinely full admissible tests. -/
theorem admissible_cutoff (n : ℕ) :
    AdmissibleTests.Admissible μ (RieszKernel.kernel γ p)
      ((spanningSets μ n).indicator (fun _ ↦ (1 : ℝ))) :=
  admissible_indicator μ p hp hn hmass r C hu hsym hCK γ hγ h2γr _
    (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne

omit p hp hn hmass r C hu hsym hCK γ hγ h2γr in
/-- These SAME original cutoffs eventually contain every point. -/
theorem eventually_mem_cutoff (x : X) : ∀ᶠ n in atTop, x ∈ spanningSets μ n := by
  filter_upwards [eventually_ge_atTop (spanningSetsIndex μ x)] with n hn
  exact mem_spanningSets_of_index_le μ x hn
end BCCK.RieszProductCutoffs
