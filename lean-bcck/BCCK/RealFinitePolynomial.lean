module
public import BCCK.RealSeriesUniqueness

/-! # Exact coefficient uniqueness for finite real vector-valued polynomials -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace BCCK.RealFinitePolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equal finite polynomials have the same coefficients within the original finite range. -/
theorem coeff_eq (N : ℕ) (a b : ℕ → E)
    (h : ∀ t : ℝ, (∑ n ∈ range N, t^n • a n) = ∑ n ∈ range N, t^n • b n)
    (n : ℕ) (hn : n < N) : a n = b n := by
  let A : ℕ → E := fun n ↦ if n < N then a n else 0
  let B : ℕ → E := fun n ↦ if n < N then b n else 0
  let F := fun t : ℝ ↦ ∑ n ∈ range N, t^n • a n
  have hA (t : ℝ) : HasSum (fun n ↦ t^n • A n) (F t) := by
    have hs : HasSum (fun n ↦ t^n • A n) (∑ n ∈ range N, t^n • A n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn ↦ by
        rw [mem_range] at hn
        simp [A,hn])
    convert hs using 1
    apply Finset.sum_congr rfl
    intro n hn
    simp [A,mem_range.mp hn]
  have hB (t : ℝ) : HasSum (fun n ↦ t^n • B n) (F t) := by
    have hs : HasSum (fun n ↦ t^n • B n) (∑ n ∈ range N, t^n • B n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn ↦ by
        rw [mem_range] at hn
        simp [B,hn])
    convert hs using 1
    dsimp only [F]
    rw [h t]
    apply Finset.sum_congr rfl
    intro n hn
    simp [B,mem_range.mp hn]
  have he := congrFun (RealSeriesUniqueness.coefficients_eq F A B
    (Eventually.of_forall hA) (Eventually.of_forall hB)) n
  simpa [A,B,hn] using he

end BCCK.RealFinitePolynomial
