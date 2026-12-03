module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.MeanInequalities

/-! # The real-order discrete moment recurrence with its actual accumulated bracket -/

@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace BCCK.DiscreteBracket

theorem sum_rpow_le_rpow_sum {I : Type*} (s : Finset I) (V : I → ℝ)
    (hV : ∀ i ∈ s, 0 ≤ V i) (q : ℝ) (hq : 1 ≤ q) :
    ∑ i ∈ s, (V i)^q ≤ (∑ i ∈ s, V i)^q := by
  classical
  let A := ∑ i ∈ s, V i
  have hA : 0 ≤ A := Finset.sum_nonneg hV
  have h (x : ℝ) (hx : 0 ≤ x) : x^q = x^(q-1)*x := by
    rw [← Real.rpow_add_one' hx (by linarith : q-1+1 ≠ 0), show q-1+1=q by ring]
  calc
    _ ≤ ∑ i ∈ s, A^(q-1) * V i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [h _ (hV i hi)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hV i hi)
        (Finset.single_le_sum hV hi) (by linarith)) (hV i hi)
    _ = _ := by rw [← Finset.mul_sum]; exact (h A hA).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Summing real moment increments keeps the pathwise bracket inside the expectation. -/
theorem terminal_le (p C : ℝ) (hp : 2 ≤ p) (hC : 0 ≤ C) (n : ℕ)
    (M V : ℕ → Ω → ℝ) (U : Ω → ℝ)
    (hM0 : M 0 = 0) (hU : ∀ i < n, ∀ ω, |M i ω| ≤ U ω)
    (hV : ∀ i < n, ∀ ω, 0 ≤ V i ω)
    (hrows : ∀ i < n, Integrable (fun ω ↦ |M i ω|^(p-2)*V i ω + V i ω^(p/2)) P)
    (hstep : ∀ i < n,
      (∫ ω, |M (i+1) ω|^p ∂P) ≤ (∫ ω, |M i ω|^p ∂P) +
        C * ∫ ω, |M i ω|^(p-2)*V i ω + V i ω^(p/2) ∂P)
    (hFinal : Integrable (fun ω ↦ U ω^(p-2) * (∑ i ∈ range n, V i ω) +
      (∑ i ∈ range n, V i ω)^(p/2)) P) :
    (∫ ω, |M n ω|^p ∂P) ≤ C * ∫ ω, U ω^(p-2) * (∑ i ∈ range n, V i ω) +
      (∑ i ∈ range n, V i ω)^(p/2) ∂P := by
  let R (i : ℕ) (ω : Ω) := |M i ω|^(p-2)*V i ω + V i ω^(p/2)
  have hN : ∀ k ≤ n, (∫ ω, |M k ω|^p ∂P) ≤ C * ∑ i ∈ range k, ∫ ω, R i ω ∂P := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hM0, Real.zero_rpow (by linarith : p ≠ 0)]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, mul_add]
      exact (hstep k (lt_of_lt_of_le (Nat.lt_succ_self _) hk)).trans
        (add_le_add_left (ih ((Nat.le_succ _).trans hk)) _)
  refine (hN n le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← integral_finsetSum (range n) (fun i hi ↦ hrows i (mem_range.mp hi))]
  apply integral_mono (integrable_finsetSum _ (fun i hi ↦ hrows i (mem_range.mp hi))) hFinal
  intro ω
  dsimp only [R]
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hU i (mem_range.mp hi) ω) (by linarith))
      (hV i (mem_range.mp hi) ω)
  · exact sum_rpow_le_rpow_sum _ _ (fun i hi ↦ hV i (mem_range.mp hi) ω) _ (by linarith)

end BCCK.DiscreteBracket
