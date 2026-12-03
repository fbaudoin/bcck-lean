module
public import BCCK.FundamentalChainSplit

/-! # Absolute values of the actual ordered heat coefficients

Positive-time heat nonnegativity identifies absolute coefficients at arbitrary real β
with the original coefficients at |β|. The argument retains both endpoint factors and
all degrees, including the scalar zero degree. No spatial or sample measure is used.
-/

@[expose] public section
noncomputable section
namespace BCCK.OrderedHeatAbsolute
variable {X : Type*} (p : ℝ → X → X → ℝ)
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y) (β : ℝ)

include hn in
/-- The literal original ordered heat tape keeps its exact coupling power under absolute value. -/
theorem abs_ordered (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) (w : Fin n → ℝ × X) :
    |FundamentalKernel.ordered p β T x y w| =
      FundamentalKernel.ordered p |β| T x y w := by
  induction n generalizing T x y with
  | zero =>
    rw [FundamentalChainSplit.ordered_empty,FundamentalChainSplit.ordered_empty]
    exact abs_of_nonneg (hn T hT x y)
  | succ n ih =>
    let v : Fin n → ℝ × X := fun i ↦ w i.castSucc
    let q := w (Fin.last n)
    have he : w = Fin.snoc v q := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [v,q]
    rw [he,FundamentalChainSplit.ordered_snoc,FundamentalChainSplit.ordered_snoc]
    by_cases ht : 0 < q.1 ∧ q.1 < T
    · simp only [ite_eq_left ht,abs_mul,
        abs_of_nonneg (hn (T-q.1) (sub_pos.mpr ht.2) x q.2),ih q.1 ht.1 q.2 y v]
    · simp only [ite_eq_right ht,abs_zero]
end BCCK.OrderedHeatAbsolute
