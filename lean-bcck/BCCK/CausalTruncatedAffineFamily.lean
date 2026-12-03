module

public import BCCK.CausalAffineContinuation

/-! # Compatible solutions when each update uses its actual finite horizon -/

@[expose] public section
noncomputable section

namespace BCCK.CausalTruncatedAffineFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Successive finite-horizon updates can be changed outside the old prefix.
The old prefix is retained by construction on the same underlying Banach space. -/
theorem exists_compatible (L P Q : ℕ → E →L[ℝ] E) (f : ℕ → E)
    (hzero : P 0 = 0) (hstep : ∀ n, P (n+1) = P n + Q n)
    (hPQ : ∀ n, (P n).comp (Q n) = 0) (hQP : ∀ n, (Q n).comp (P n) = 0)
    (hQQ : ∀ n, (Q n).comp (Q n) = Q n)
    (htrunc : ∀ n x, P n (f (n+1) + L (n+1) x) = P n (f n + L n x))
    (hcausal : ∀ n, ((P n).comp (L (n+1))).comp (Q n) = 0)
    (hsmall : ∀ n, ‖(Q n).comp (L (n+1))‖ < 1) :
    ∃ x : ℕ → E, (∀ n, P n (x n) = x n) ∧
      (∀ n, x n = P n (f n + L n (x n))) ∧ (∀ n, P n (x (n+1)) = x n) := by
  let Prefix := fun n : ℕ ↦ {x : E // P n x = x ∧ x = P n (f n + L n x)}
  have hinit : Prefix 0 := ⟨0, by rw [hzero, zero_apply], by rw [hzero, zero_apply]⟩
  have hnext (n : ℕ) (x : Prefix n) :
      ∃ y : Prefix (n+1), P n y.val = x.val := by
    have hQ : Q n x.val = 0 := by
      conv_lhs => rw [← x.property.1]
      exact congrFun (congrArg DFunLike.coe (hQP n)) x.val
    have hx : x.val = P n (f (n+1) + L (n+1) x.val) :=
      x.property.2.trans (htrunc n x.val).symm
    obtain ⟨y, hyold, hysup, hy⟩ :=
      CausalAffineContinuation.extend (L (n+1)) (P n) (Q n) (f (n+1)) x.val
        x.property.1 hQ hx (hPQ n) (hQQ n) (hcausal n) (hsmall n)
    rw [← hstep n] at hysup hy
    exact ⟨⟨y, hysup, hy⟩, hyold⟩
  let y : (n : ℕ) → Prefix n := Nat.rec hinit (fun n x ↦ (hnext n x).choose)
  refine ⟨fun n ↦ (y n).val, fun n ↦ (y n).property.1, fun n ↦ (y n).property.2, ?_⟩
  intro n
  exact (hnext n (y n)).choose_spec

end BCCK.CausalTruncatedAffineFamily
