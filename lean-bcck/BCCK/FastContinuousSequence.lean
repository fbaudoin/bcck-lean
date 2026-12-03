module
public import BCCK.MetricKolmogorovChaining
public import Mathlib.Topology.UniformSpace.UniformApproximation
/-! # Uniform limits of continuous sequences with eventual geometric increments

The pointwise selected limit is derived from an actual geometric Cauchy estimate.
The same limit is uniform, and continuous, on each set with a common tail bound.
No measurability or capacity assumption is hidden in the selected value.
-/

@[expose] public section
open Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FastContinuousSequence
variable {X : Type*} (f : ℕ → X → ℝ)

def value (x : X) : ℝ := by
  classical
  exact if h : ∃ y : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 y) then Classical.choose h else 0

theorem tendsto_value (x : X) (h : ∃ y : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 y)) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (value f x)) := by
  rw [value,dite_eq_left h]
  exact Classical.choose_spec h

variable (S : Set X) (N : ℕ)
  (hinc : ∀ n, N ≤ n → ∀ x ∈ S,
    edist (f n x) (f (n+1) x) ≤ (1/2 : ℝ≥0∞)^n)

include hinc in
theorem tendsto_on (x : X) (hx : x ∈ S) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (value f x)) := by
  obtain ⟨y,hy,_⟩ := MetricKolmogorovChaining.exists_limit_of_eventual_geometric
    (fun n ↦ f n x) (1/2) (by norm_num) N (fun n hn ↦ hinc n hn x hx)
  exact tendsto_value f x ⟨y,hy⟩

include hinc in
theorem tail_bound (n : ℕ) (hn : N ≤ n) (x : X) (hx : x ∈ S) :
    edist (f n x) (value f x) ≤ (1/2 : ℝ≥0∞)^n / (1-1/2) := by
  obtain ⟨y,hy,hb⟩ := MetricKolmogorovChaining.exists_limit_of_eventual_geometric
    (fun n ↦ f n x) (1/2) (by norm_num) N (fun n hn ↦ hinc n hn x hx)
  have he := tendsto_nhds_unique hy (tendsto_on f S N hinc x hx)
  simpa only [he] using hb n hn

include hinc in
theorem uniform_limit : TendstoUniformlyOn f (value f) atTop S := by
  apply EMetric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hp := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2 : ℝ≥0∞) < 1)
  have hl : Tendsto (fun n : ℕ ↦ (1/2 : ℝ≥0∞)^n / (1-1/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.zero_div] using
      (ENNReal.continuous_div_const (1-1/2) (by norm_num)).continuousAt.tendsto.comp hp
  have hs := (tendsto_order.mp hl).2 ε hε
  filter_upwards [hs,eventually_ge_atTop N] with n hn hN x hx
  rw [edist_comm]
  exact (tail_bound f S N hinc n hN x hx).trans_lt hn

variable [TopologicalSpace X]
include hinc in
theorem continuousOn_value (hf : ∀ n, Continuous (f n)) : ContinuousOn (value f) S :=
  (uniform_limit f S N hinc).continuousOn
    (Eventually.of_forall (fun n ↦ (hf n).continuousOn)).frequently
end BCCK.FastContinuousSequence
