module
public import BCCK.PositiveFormContraction
public import BCCK.SymmetricSemigroupResolvent

/-! # Actual bounded semigroup difference-form contractions

The genuine positive form I−T_t is constructed from the original symmetric
contractions. Uniform power bounds derive its contraction under every T_s and
the exact half-time cross estimate, with no target form hypothesis.
-/

@[expose] public section
open scoped InnerProductSpace NNReal
noncomputable section
namespace BCCK.SemigroupDifferenceForm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))

def form (t : ℝ≥0) : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ u (v-T t v))
    (by intros; simp only [inner_add_left])
    (by intros; simp only [inner_smul_left, conj_trivial, smul_eq_mul])
    (by intros; simp only [map_add, add_sub_add_comm, inner_add_right])
    (by intros; simp only [map_smul, ← smul_sub, inner_smul_right, smul_eq_mul])

include hsym in
theorem symm (t : ℝ≥0) (u v : H) : form T t u v = form T t v u := by
  change inner ℝ u (v-T t v) = inner ℝ v (u-T t u)
  rw [inner_sub_right,inner_sub_right,← hsym t u v]
  rw [real_inner_comm v u,real_inner_comm (T t u) v]

include hcon in
theorem nonneg (t : ℝ≥0) (u : H) : 0 ≤ form T t u u := by
  change 0 ≤ inner ℝ u (u-T t u)
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  have he := real_inner_le_norm u (T t u)
  have hn := mul_le_mul_of_nonneg_left (hcon t u) (norm_nonneg u)
  nlinarith

include hcon in
theorem bound (t : ℝ≥0) (u : H) : form T t u u ≤ 2*‖u‖^2 := by
  change inner ℝ u (u-T t u) ≤ _
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  have he := abs_le.mp (show |inner ℝ u (T t u)| ≤ ‖u‖*‖T t u‖ by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u (T t u))
  have hn := mul_le_mul_of_nonneg_left (hcon t u) (norm_nonneg u)
  nlinarith [he.1]

include hadd in
theorem commute (s t : ℝ≥0) (u : H) : T s (T t u) = T t (T s u) := by
  have he := congrArg (fun L : H →L[ℝ] H ↦ L u) (hadd s t)
  have he' := congrArg (fun L : H →L[ℝ] H ↦ L u) (hadd t s)
  rw [add_comm t s] at he'
  simpa only [ContinuousLinearMap.comp_apply] using he.trans he'.symm

include hsym hadd in
theorem action_symmetric (t s : ℝ≥0) (u v : H) :
    form T t (T s u) v = form T t u (T s v) := by
  change inner ℝ (T s u) (v-T t v) = inner ℝ u (T s v-T t (T s v))
  rw [hsym s,map_sub,commute T hadd s t]

include hcon hsym hadd in
theorem action_le (t s : ℝ≥0) (u : H) :
    form T t (T s u) (T s u) ≤ form T t u u := by
  have hp : ∀ n : ℕ, ‖(((T s).toLinearMap^n) u)‖ ≤ ‖u‖ := by
    intro n
    induction n with
    | zero => simp only [pow_zero,one_apply_eq_self,le_refl]
    | succ n ih =>
      rw [pow_succ']
      change ‖T s (((T s).toLinearMap^n) u)‖ ≤ _
      exact (hcon s _).trans ih
  apply PositiveFormContraction.apply_le_of_bounded_powers (form T t)
    (symm T hsym t) (nonneg T hcon t) (T s).toLinearMap
    (action_symmetric T hsym hadd t s) u (2*‖u‖^2)
  intro n
  exact (bound T hcon t _).trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hp n))
      (by norm_num))

include hcon hsym hadd in
theorem cross_le (t s : ℝ≥0) (u : H) : form T t u (T s u) ≤ form T t u u := by
  have he := action_symmetric T hsym hadd t (s/2) u (T (s/2) u)
  have htime := congrArg (fun L : H →L[ℝ] H ↦ L u) (hadd (s/2) (s/2))
  have hs : s/2+s/2 = s := by ring
  simp only [ContinuousLinearMap.comp_apply,hs] at htime
  rw [htime] at he
  rw [← he]
  exact action_le T hcon hsym hadd t (s/2) u
end BCCK.SemigroupDifferenceForm
