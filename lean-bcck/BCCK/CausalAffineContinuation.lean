module

public import BCCK.FiniteVolterraAffine

/-! # Continuing the same affine equation across another time interval -/

@[expose] public section
open scoped NNReal
noncomputable section

namespace BCCK.CausalAffineContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extend a solved prefix by contracting the new interval of the same equation.
The prefix of the continuation agrees with the original solution. -/
theorem extend (L P Q : E →L[ℝ] E) (f x : E)
    (hP : P x = x) (hQ : Q x = 0) (hx : x = P (f + L x))
    (hPP : P.comp Q = 0) (hQQ : Q.comp Q = Q)
    (hcausal : (P.comp L).comp Q = 0) (hsmall : ‖Q.comp L‖ < 1) :
    ∃ y, P y = x ∧ (P+Q) y = y ∧ y = (P+Q) (f + L y) := by
  let F := fun w : E ↦ Q (f + L x) + Q (L w)
  have hLip : LipschitzWith ‖Q.comp L‖₊ F := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    change dist (Q (f + L x) + (Q.comp L) y) (Q (f + L x) + (Q.comp L) z) ≤ _
    rw [dist_add_left, dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (Q.comp L).le_opNorm (y-z)
  have hCon : ContractingWith ‖Q.comp L‖₊ F := ⟨by exact_mod_cast hsmall, hLip⟩
  let w := ContractingWith.fixedPoint F hCon
  have hw : w = Q (f + L (x+w)) := by
    have hw' : F w = w := ContractingWith.fixedPoint_isFixedPt hCon
    rw [show Q (f + L (x+w)) = F w by simp only [F, map_add, add_assoc]]
    exact hw'.symm
  have hwP : P w = 0 := by
    rw [hw]
    exact congrFun (congrArg DFunLike.coe hPP) _
  have hwQ : Q w = w := by
    conv_lhs => rw [hw]
    exact (congrFun (congrArg DFunLike.coe hQQ) _).trans hw.symm
  have hwL : P (L w) = 0 := by
    rw [hw]
    exact congrFun (congrArg DFunLike.coe hcausal) _
  have hsol : P (f + L (x+w)) = x := by
    rw [show P (f + L (x+w)) = P (f + L x) + P (L w) by
      simp only [map_add, add_assoc], ← hx, hwL, add_zero]
  refine ⟨x+w, ?_, ?_, ?_⟩
  · rw [map_add, hP, hwP, add_zero]
  · simp only [add_apply, map_add, hP, hQ, hwP, hwQ, add_zero, zero_add]
  · rw [add_apply, hsol, ← hw]

end BCCK.CausalAffineContinuation
