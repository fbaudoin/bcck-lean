module
public import BCCK.FormCapacity
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
/-! # Genuine countable capacity covers from convergent series of form tests

A norm-summable series in the actual complete form space maps to an actual
pointwise-a.e. spatial L² series. If its genuine summands are nonnegative and
at least one on their respective open sets, its genuine sum is an admissible
test on the countable open union. The resulting capacity bound uses the square
of the sum of actual form norms. No countable subadditivity, quasi-continuity,
finite spatial volume or hitting/capacity criterion is supplied as a premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FormCapacitySeries
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ)

omit [TopologicalSpace X] [BorelSpace X] in
/-- The actual form-space series has a genuine pointwise-a.e. spatial sum. -/
theorem ae_hasSum (u : ℕ → V) (hu : Summable (fun n ↦ ‖u n‖)) :
    ∀ᵐ x ∂μ, HasSum (fun n ↦ (j (u n) : X → ℝ) x) ((j (∑' n, u n) : X → ℝ) x) := by
  have hjs : Summable (fun n ↦ ‖j (u n)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ j.le_opNorm (u n)) (hu.mul_left ‖j‖)
  have hfinite := tsum_enorm_ne_top_iff_summable_norm.mpr hjs
  have h := Lp.hasSum_coeFn_tsum hfinite
  rw [j.map_tsum hu.of_norm]
  exact h

/-- A genuine summable family of nonnegative tests constructs one test for the open union. -/
theorem countable_cover_capacity_le (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (u : ℕ → V) (hu : Summable (fun n ↦ ‖u n‖))
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ (j (u n) : X → ℝ) x)
    (ht : ∀ n, ∀ᵐ x ∂μ.restrict (U n), 1 ≤ (j (u n) : X → ℝ) x) :
    FormCapacity.capacity μ j (⋃ n, U n) ≤ ENNReal.ofReal ((∑' n, ‖u n‖)^2) := by
  have hglobal : ∀ n, ∀ᵐ x ∂μ, x ∈ U n → 1 ≤ (j (u n) : X → ℝ) x := by
    intro n
    exact (ae_restrict_iff' (hU n).measurableSet).mp (ht n)
  have htest : ∀ᵐ x ∂μ.restrict (⋃ n, U n),
      1 ≤ (j (∑' n, u n) : X → ℝ) x := by
    rw [ae_restrict_iff' (isOpen_iUnion hU).measurableSet]
    filter_upwards [ae_hasSum μ j u hu,ae_all_iff.mpr hn,ae_all_iff.mpr hglobal]
      with x hx hnon htest hxU
    obtain ⟨n,hxn⟩ := mem_iUnion.mp hxU
    exact (htest n hxn).trans (le_hasSum hx n (fun m _ ↦ hnon m))
  exact (FormCapacity.capacity_le μ j _ (isOpen_iUnion hU) (∑' n, u n) htest).trans
    (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (tsum_nonneg (fun _ ↦ norm_nonneg _))).mpr
      (norm_tsum_le_tsum_norm hu)))
end BCCK.FormCapacitySeries
