module
public import BCCK.FiniteProductL2Tensor
/-! # Literal finite prefix/suffix splitting preserves the original product measure

Actual finite-index equivalence and sum-index product measure transport give
one measurable equivalence, whose values are Fin.castAdd/Fin.natAdd restrictions
and whose inverse is exactly Fin.append. Empty factors use their genuine
zero-fold product measures; no finite total mass or probability hypothesis is used.
-/
@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.TupleAppendMeasure
variable {X : Type*} [MeasurableSpace X]

/-- The actual finite before/after coordinate equivalence. -/
def split (n m : ℕ) : (Fin (n+m) → X) ≃ᵐ (Fin n → X) × (Fin m → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin m ↦ X) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ X))

/-- Original coordinates retain their exact prefix/suffix indices. -/
theorem split_apply (n m : ℕ) (s : Fin (n+m) → X) :
    split (X := X) n m s = (fun i ↦ s (i.castAdd m),fun j ↦ s (j.natAdd n)) := by
  apply Prod.ext
  · funext i
    have h := MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv.symm
      (β := fun _ : Fin n ⊕ Fin m ↦ X) s (i.castAdd m)
    simpa [split,MeasurableEquiv.sumPiEquivProdPi,Equiv.sumPiEquivProdPi,
      finSumFinEquiv_symm_apply_castAdd] using h
  · funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv.symm
      (β := fun _ : Fin n ⊕ Fin m ↦ X) s (j.natAdd n)
    simpa [split,MeasurableEquiv.sumPiEquivProdPi,Equiv.sumPiEquivProdPi,
      finSumFinEquiv_symm_apply_natAdd] using h

/-- Literal concatenation recovers the two original tuples. -/
theorem split_append (n m : ℕ) (s : Fin n → X) (t : Fin m → X) :
    split (X := X) n m (Fin.append s t) = (s,t) := by
  rw [split_apply]
  simp

/-- The genuine inverse is exactly Fin.append. -/
theorem split_symm (n m : ℕ) (q : (Fin n → X) × (Fin m → X)) :
    (split (X := X) n m).symm q = Fin.append q.1 q.2 := by
  apply (split (X := X) n m).injective
  rw [MeasurableEquiv.apply_symm_apply,split_append]

variable (μ : Measure X) [SigmaFinite μ]
/-- The original finite Pi measure splits into the actual two Pi measures. -/
theorem measurePreserving_split (n m : ℕ) :
    MeasurePreserving (split (X := X) n m) (FiniteProductL2Tensor.tupleMeasure μ (n+m))
      ((FiniteProductL2Tensor.tupleMeasure μ n).prod (FiniteProductL2Tensor.tupleMeasure μ m)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ μ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin m ↦ μ) finSumFinEquiv.symm)
end BCCK.TupleAppendMeasure
