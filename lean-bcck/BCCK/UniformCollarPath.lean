module

public import BCCK.FiniteCollarPath
public import BCCK.DyadicCollarGrid
public import Mathlib.Algebra.BigOperators.Intervals

/-! # UniformCollarPath

Each positive dyadic increment list is exactly its own reversal. Its original
path cylinder is proved equal to the literal dyadic-grid product times the
actual endpoint observable, with total elapsed time exactly the horizon.
No supplied reversed-path law or killed symmetry is used.
-/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.UniformCollarPath
variable {X Ω : Type*} [MetricSpace X]

/-- Every dyadic increment is genuinely positive; the list is its own reversal. -/
def increments (h : ℝ≥0) (hh : 0 < h) (n : ℕ) : List {s : ℝ≥0 // 0 < s} :=
  List.replicate (2^n) ⟨DyadicCollarGrid.step h n, DyadicCollarGrid.step_pos h hh n⟩

theorem reverse_increments (h : ℝ≥0) (hh : 0 < h) (n : ℕ) :
    (increments h hh n).reverse = increments h hh n := List.reverse_replicate

theorem increments_ne_nil (h : ℝ≥0) (hh : 0 < h) (n : ℕ) : increments h hh n ≠ [] := by
  simp only [increments, ne_eq, List.replicate_eq_nil_iff]
  exact ne_of_gt (pow_pos (by decide : 0 < (2 : ℕ)) n)

theorem sample_replicate (z : X) (R : ℝ) (m : ℕ) (B : ℝ≥0 → Ω → X)
    (g : X →ᵇ ℝ) (s : {s : ℝ≥0 // 0 < s}) (N : ℕ) (T : ℝ≥0) (ω : Ω) :
    FiniteCollarPath.sample z R m B g (List.replicate N s) T ω =
      (∏ j ∈ Finset.range N, BallSurvivalCutoff.value z R m (B (T + ((j+1 : ℕ) : ℝ≥0)*s) ω)) *
        g (B (T + (N : ℝ≥0)*s) ω) := by
  induction N generalizing T with
  | zero => simp [FiniteCollarPath.sample]
  | succ N ih =>
    rw [List.replicate_succ, FiniteCollarPath.sample, ih, Finset.prod_range_succ']
    have ht : (T + s) + (N : ℝ≥0)*s = T + ((N+1 : ℕ) : ℝ≥0)*s := by
      push_cast
      ring
    rw [ht]
    have he : (∏ j ∈ Finset.range N,
        BallSurvivalCutoff.value z R m (B ((T+s) + ((j+1 : ℕ) : ℝ≥0)*s) ω)) =
        ∏ j ∈ Finset.range N,
        BallSurvivalCutoff.value z R m (B (T + ((j+1+1 : ℕ) : ℝ≥0)*s) ω) := by
      apply Finset.prod_congr rfl
      intro j _
      congr 2
      push_cast
      ring
    rw [he]
    change _ = _ * BallSurvivalCutoff.value z R m (B (T + ((0+1 : ℕ) : ℝ≥0)*s) ω) * _
    simp only [Nat.zero_add, Nat.cast_one, one_mul]
    change BallSurvivalCutoff.value z R m (B (T+s) ω) * (_ * _) = _
    ring

theorem product_grid (h : ℝ≥0) (hh : 0 < h) (n : ℕ) (f : ℝ≥0 → ℝ) :
    (∏ v ∈ DyadicCollarGrid.grid h n, f v) =
      ∏ j ∈ Finset.range (2^n), f (((j+1 : ℕ) : ℝ≥0) * DyadicCollarGrid.step h n) := by
  rw [DyadicCollarGrid.grid, Finset.prod_image]
  · have he : Finset.Icc 1 (2^n) = Finset.Ico 1 (2^n+1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [he, Finset.prod_Ico_eq_prod_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  · intro i _ j _ hij
    exact Nat.cast_injective ((mul_left_inj' (DyadicCollarGrid.step_pos h hh n).ne').mp hij)

theorem sample_increments (z : X) (R : ℝ) (m : ℕ) (B : ℝ≥0 → Ω → X)
    (g : X →ᵇ ℝ) (h : ℝ≥0) (hh : 0 < h) (n : ℕ) (T : ℝ≥0) (ω : Ω) :
    FiniteCollarPath.sample z R m B g (increments h hh n) T ω =
      (∏ v ∈ DyadicCollarGrid.grid h n, BallSurvivalCutoff.value z R m (B (T+v) ω)) *
        g (B (T+h) ω) := by
  rw [increments, sample_replicate, product_grid h hh n]
  have he : ((2^n : ℕ) : ℝ≥0) * DyadicCollarGrid.step h n = h := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, DyadicCollarGrid.step]
    exact mul_div_cancel₀ _ (by positivity)
  rw [he]

end BCCK.UniformCollarPath
