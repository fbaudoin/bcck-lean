module
public import BCCK.MetricKolmogorovDyadic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Complete limits of geometrically controlled net chains

Actual close-net edges imply Cauchy chains and limits in the original complete
target, with uniform geometric tail and same-scale modulus estimates. This
deterministic lemma does not yet assert a measurable stochastic modification.
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.MetricKolmogorovChaining
variable {T E : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace E]

lemma projection_adjacent (F : ℕ → Finset T) (π : ℕ → T → T)
    (hπ : ∀ n t, π n t ∈ F n)
    (hd : ∀ n t, edist t (π n t) ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞))
    (n : ℕ) (t : T) : (π n t, π (n+1) t) ∈ MetricKolmogorovDyadic.edges F n := by
  classical
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨hπ n t, hπ (n+1) t⟩, ?_⟩
  calc
    edist (π n t) (π (n+1) t) ≤ edist (π n t) t + edist t (π (n+1) t) := edist_triangle _ _ _
    _ ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) +
        (((1/2 : ℝ≥0)^(n+1) : ℝ≥0) : ℝ≥0∞) := by
      rw [edist_comm (π n t) t]
      exact add_le_add (hd n t) (hd (n+1) t)
    _ ≤ _ := by
      push_cast
      rw [pow_succ]
      calc
        _ ≤ (1/2 : ℝ≥0∞)^n + (1/2 : ℝ≥0∞)^n :=
          add_le_add le_rfl (mul_le_of_le_one_right zero_le (by norm_num))
        _ ≤ _ := by rw [← two_mul]; gcongr; norm_num

lemma projection_close (F : ℕ → Finset T) (π : ℕ → T → T)
    (hπ : ∀ n t, π n t ∈ F n)
    (hd : ∀ n t, edist t (π n t) ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞))
    (n : ℕ) (s t : T) (hst : edist s t ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞)) :
    (π n s, π n t) ∈ MetricKolmogorovDyadic.edges F n := by
  classical
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨hπ n s, hπ n t⟩, ?_⟩
  calc
    edist (π n s) (π n t) ≤ edist (π n s) s + edist s t + edist t (π n t) :=
      edist_triangle4 _ _ _ _
    _ ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) +
        (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) +
        (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) := by
      rw [edist_comm (π n s) s]
      exact add_le_add (add_le_add (hd n s) hst) (hd n t)
    _ = _ := by push_cast; ring

lemma exists_limit_of_eventual_geometric [CompleteSpace E] (f : ℕ → E)
    (θ : ℝ≥0∞) (hθ : θ < 1) (N : ℕ)
    (hf : ∀ n, N ≤ n → edist (f n) (f (n+1)) ≤ θ^n) :
    ∃ y, Tendsto f atTop (𝓝 y) ∧
      ∀ n, N ≤ n → edist (f n) y ≤ θ^n/(1-θ) := by
  have hshift : ∀ k, edist (f (k+N)) (f (k+N+1)) ≤ θ^N*θ^k := by
    intro k
    simpa only [pow_add, mul_comm] using hf (k+N) (Nat.le_add_left N k)
  have hc := cauchySeq_of_edist_le_geometric (f := fun k ↦ f (k+N)) θ (θ^N) hθ
    (ENNReal.pow_ne_top hθ.ne_top) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hshift)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hy' : Tendsto f atTop (𝓝 y) := (tendsto_add_atTop_iff_nat N).mp hy
  refine ⟨y, hy', ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hbound := edist_le_of_edist_le_geometric_of_tendsto (f := fun k ↦ f (k+N)) θ (θ^N)
    (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hshift) hy k
  simpa only [pow_add, mul_comm, Nat.add_comm] using hbound

lemma exists_extension [CompleteSpace E] (F : ℕ → Finset T) (π : ℕ → T → T)
    (hπ : ∀ n t, π n t ∈ F n)
    (hd : ∀ n t, edist t (π n t) ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞))
    (Z : T → E) (θ : ℝ≥0∞) (hθ : θ < 1) (N : ℕ)
    (hg : ∀ n, N ≤ n → ∀ e ∈ MetricKolmogorovDyadic.edges F n,
      edist (Z e.1) (Z e.2) ≤ θ^n) :
    ∃ Y : T → E, (∀ t, Tendsto (fun n ↦ Z (π n t)) atTop (𝓝 (Y t))) ∧
      (∀ n, N ≤ n → ∀ t, edist (Z (π n t)) (Y t) ≤ θ^n/(1-θ)) ∧
      ∀ n, N ≤ n → ∀ s t,
        edist s t ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) →
        edist (Y s) (Y t) ≤ θ^n/(1-θ)+θ^n+θ^n/(1-θ) := by
  have hlim (t : T) := exists_limit_of_eventual_geometric (fun n ↦ Z (π n t)) θ hθ N
    (fun n hn ↦ hg n hn _ (projection_adjacent F π hπ hd n t))
  choose Y hY htail using hlim
  refine ⟨Y, hY, (fun n hn t ↦ htail t n hn), ?_⟩
  intro n hn s t hst
  calc
    edist (Y s) (Y t) ≤ edist (Y s) (Z (π n s)) +
        edist (Z (π n s)) (Z (π n t)) + edist (Z (π n t)) (Y t) :=
      edist_triangle4 _ _ _ _
    _ ≤ _ := by
      rw [edist_comm (Y s) (Z (π n s))]
      exact add_le_add (add_le_add (htail s n hn)
        (hg n hn _ (projection_close F π hπ hd n s t hst))) (htail t n hn)

end BCCK.MetricKolmogorovChaining
