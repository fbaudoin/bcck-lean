module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-! # The bounded affine fixed point of a finite coordinate Volterra equation -/

@[expose] public section
open scoped BigOperators NNReal
noncomputable section

namespace BCCK.FiniteVolterraAffine

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Bounded row action on a finite family of Banach-valued classes. -/
def row (A : I → I → ℝ) (i : I) : (I → E) →L[ℝ] E :=
  ∑ j, A i j • ContinuousLinearMap.proj j

theorem row_apply (A : I → I → ℝ) (i : I) (u : I → E) :
    row A i u = ∑ j, A i j • u j := by
  simp only [row, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply]

/-- The finite row action is bounded by the literal absolute coefficients. -/
theorem norm_row_apply_le (A : I → I → ℝ) (i : I) (u : I → E) :
    ‖row A i u‖ ≤ (∑ j, |A i j|) * ‖u‖ := by
  rw [row_apply]
  calc
    _ ≤ ∑ j, ‖A i j • u j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |A i j| * ‖u‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- The original deterministic and diagonal stochastic coordinate maps are retained. -/
def operator (A : I → I → ℝ) (J : E →L[ℝ] E) (S : I → E →L[ℝ] E) :
    (I → E) →L[ℝ] (I → E) :=
  ContinuousLinearMap.pi (fun i ↦ J.comp (row A i) + (S i).comp (ContinuousLinearMap.proj i))

theorem operator_apply (A : I → I → ℝ) (J : E →L[ℝ] E) (S : I → E →L[ℝ] E)
    (u : I → E) (i : I) :
    operator A J S u i = J (∑ j, A i j • u j) + S i (u i) := by
  simp only [operator, ContinuousLinearMap.pi_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, row_apply]

/-- The finite coordinate estimate uses a common deterministic and stochastic bound. -/
theorem norm_apply_le (A : I → I → ℝ) (J : E →L[ℝ] E) (S : I → E →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : ‖J‖ ≤ a) (hS : ∀ i, ‖S i‖ ≤ b)
    (u : I → E) :
    ‖operator A J S u‖ ≤ (a*(∑ i, ∑ j, |A i j|)+b)*‖u‖ := by
  classical
  have hnonneg : 0 ≤ (a*(∑ i, ∑ j, |A i j|)+b)*‖u‖ :=
    mul_nonneg (add_nonneg (mul_nonneg ha (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j))) hb) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hnonneg).2
  intro i
  have hrow : (∑ j, |A i j|) ≤ ∑ k, ∑ j, |A k j| :=
    Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg (fun j _ ↦ abs_nonneg (A k j)))
      (Finset.mem_univ i)
  have hj : ‖J (row A i u)‖ ≤ a * ((∑ k, ∑ j, |A k j|) * ‖u‖) :=
    (J.le_of_opNorm_le hJ _).trans (mul_le_mul_of_nonneg_left
      ((norm_row_apply_le A i u).trans (mul_le_mul_of_nonneg_right hrow (norm_nonneg _))) ha)
  have hs : ‖S i (u i)‖ ≤ b * ‖u‖ :=
    ((S i).le_of_opNorm_le (hS i) _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) hb)
  rw [operator_apply, ← row_apply]
  exact (norm_add_le _ _).trans ((add_le_add hj hs).trans_eq (by ring))

/-- A genuinely contracting original predictable update has a solution in the same complete classes. -/
theorem exists_fixed_point [CompleteSpace E] (A : I → I → ℝ) (J : E →L[ℝ] E) (S : I → E →L[ℝ] E)
    (f : I → E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : ‖J‖ ≤ a)
    (hS : ∀ i, ‖S i‖ ≤ b) (hSmall : a*(∑ i, ∑ j, |A i j|)+b < 1) :
    ∃ u : I → E, ∀ i, u i = f i + J (∑ j, A i j • u j) + S i (u i) := by
  let K : ℝ≥0 := ⟨a*(∑ i, ∑ j, |A i j|)+b,
    add_nonneg (mul_nonneg ha (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j))) hb⟩
  let F : (I → E) → (I → E) := fun u ↦ f + operator A J S u
  have hLip : LipschitzWith K F := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (f + operator A J S u) (f + operator A J S v) ≤ _
    rw [dist_add_left, dist_eq_norm, ← map_sub, dist_eq_norm]
    exact norm_apply_le A J S a b ha hb hJ hS (u-v)
  have hContract : ContractingWith K F := ⟨by exact_mod_cast hSmall, hLip⟩
  let u := ContractingWith.fixedPoint F hContract
  have hfix := ContractingWith.fixedPoint_isFixedPt hContract
  refine ⟨u, fun i ↦ ?_⟩
  have hi : (f + operator A J S u) i = u i := congrFun hfix i
  rw [Pi.add_apply, operator_apply, ← add_assoc] at hi
  exact hi.symm

end BCCK.FiniteVolterraAffine
