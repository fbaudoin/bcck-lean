module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Contractive spectral multipliers of an orthogonal Hilbert family

The family may live in any real Hilbert space. No Gaussian completeness,
spatial covariance kernel, point evaluation or covariance diagonal is required.
On the family's closed span the exponential multipliers form a contraction
semigroup. On the ambient space their value at time zero is the orthogonal
projection onto that span; ambient completeness of the family is not asserted.
-/

@[expose] public section
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.OrthogonalDamping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℝ (H n)]

/-- A bounded scalar multiplier on the actual Hilbert direct sum. -/
def diagonal (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) : lp H 2 →L[ℝ] lp H 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun n ↦ a n • x n, (lp.memℓp x).mono' (fun n ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha n))⟩
      map_add' x y := by ext n; exact smul_add _ _ _
      map_smul' c x := by ext n; exact smul_comm _ _ _ }
    1 (fun x ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) (fun n ↦ by
        change ‖a n • x n‖ ≤ ‖x n‖
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha n)))

/-- Literal coordinate action of the direct-sum multiplier. -/
theorem diagonal_apply (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (x : lp H 2) (n : ℕ) :
    diagonal a ha x n = a n • x n := rfl

/-- Every bounded-by-one diagonal multiplier contracts the Hilbert norm. -/
theorem norm_diagonal_le (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (x : lp H 2) :
    ‖diagonal a ha x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro n
  rw [diagonal_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha n)

variable [∀ n, CompleteSpace (H n)]
variable {J : ∀ n, H n →ₗᵢ[ℝ] E} (hJ : OrthogonalFamily ℝ H J)

/-- The adjoint of the orthogonal summation isometry is also a contraction. -/
theorem norm_adjoint_sum_le (x : E) :
    ‖hJ.linearIsometry.toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ := by
  let y := hJ.linearIsometry.toContinuousLinearMap.adjoint x
  have hi : ‖y‖ ^ 2 = inner ℝ (hJ.linearIsometry y) x := by
    rw [← real_inner_self_eq_norm_sq]
    exact ContinuousLinearMap.adjoint_inner_right _ y x
  have hb := real_inner_le_norm (hJ.linearIsometry y) x
  rw [hJ.linearIsometry.norm_map, ← hi] at hb
  dsimp only [y] at hb ⊢
  nlinarith [norm_nonneg (hJ.linearIsometry.toContinuousLinearMap.adjoint x), norm_nonneg x]

/-- The actual ambient-space multiplier, constructed using orthogonal summation
and its adjoint. It kills the orthogonal complement of the closed family span. -/
def multiplier (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) : E →L[ℝ] E :=
  hJ.linearIsometry.toContinuousLinearMap.comp
    ((diagonal a ha).comp hJ.linearIsometry.toContinuousLinearMap.adjoint)

/-- No density assumption is needed for the ambient contraction estimate. -/
theorem norm_multiplier_le (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (x : E) :
    ‖multiplier hJ a ha x‖ ≤ ‖x‖ := by
  change ‖hJ.linearIsometry (diagonal a ha
    (hJ.linearIsometry.toContinuousLinearMap.adjoint x))‖ ≤ _
  rw [hJ.linearIsometry.norm_map]
  exact (norm_diagonal_le _ _ _).trans (norm_adjoint_sum_le hJ x)

/-- The adjoint genuinely recovers the Hilbert coefficients of a constructed sum. -/
theorem adjoint_sum_apply (x : lp H 2) :
    hJ.linearIsometry.toContinuousLinearMap.adjoint (hJ.linearIsometry x) = x :=
  congrArg (fun f : lp H 2 →L[ℝ] lp H 2 ↦ f x) hJ.linearIsometry.adjoint_comp_self

/-- Action on every convergent Hilbert direct-sum expansion. -/
theorem multiplier_sum (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (x : lp H 2) :
    multiplier hJ a ha (hJ.linearIsometry x) = hJ.linearIsometry (diagonal a ha x) := by
  change hJ.linearIsometry (diagonal a ha
    (hJ.linearIsometry.toContinuousLinearMap.adjoint (hJ.linearIsometry x))) = _
  rw [adjoint_sum_apply]

/-- The exact scalar action holds on every actual component of the family. -/
theorem multiplier_component (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (n : ℕ) (x : H n) :
    multiplier hJ a ha (J n x) = a n • J n x := by
  classical
  rw [← hJ.linearIsometry_apply_single x, multiplier_sum, ← map_smul]
  congr 1
  ext i
  by_cases hi : i = n
  · subst i; simp [diagonal_apply]
  · simp [diagonal_apply, lp.single_apply, hi]

/-- Passing a genuine unconditional expansion through the constructed multiplier. -/
theorem multiplier_hasSum (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    (x : ∀ n, H n) (S : E) (hs : HasSum (fun n ↦ J n (x n)) S) :
    HasSum (fun n ↦ a n • J n (x n)) (multiplier hJ a ha S) := by
  simpa only [multiplier_component] using (multiplier hJ a ha).hasSum hs

/-- The exponential order multiplier is bounded by one at every nonnegative time. -/
theorem exp_bound (r : ℝ≥0) (n : ℕ) : |Real.exp (-((n : ℝ) * r))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) r.coe_nonneg)

/-- Spectral damping by exp(-n r), including the scalar order zero. -/
def damping (r : ℝ≥0) : E →L[ℝ] E :=
  multiplier hJ (fun n ↦ Real.exp (-((n : ℝ) * r))) (exp_bound r)

/-- Exact action of damping on the actual orthogonal components. -/
theorem damping_component (r : ℝ≥0) (n : ℕ) (x : H n) :
    damping hJ r (J n x) = Real.exp (-((n : ℝ) * r)) • J n x :=
  multiplier_component hJ _ _ n x

/-- Damping is contractive on the ambient Hilbert space. -/
theorem norm_damping_le (r : ℝ≥0) (x : E) : ‖damping hJ r x‖ ≤ ‖x‖ :=
  norm_multiplier_le hJ _ _ x

/-- The actual damped sum is obtained by a justified continuous linear exchange. -/
theorem damping_hasSum (r : ℝ≥0) (x : ∀ n, H n) (S : E)
    (hs : HasSum (fun n ↦ J n (x n)) S) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n : ℝ) * r)) • J n (x n)) (damping hJ r S) :=
  multiplier_hasSum hJ _ _ x S hs

/-- The exponential order multipliers obey the semigroup law without a completeness
claim for the original family inside the ambient space. -/
theorem damping_add (r s : ℝ≥0) :
    damping hJ (r + s) = (damping hJ r).comp (damping hJ s) := by
  ext x
  simp only [damping, multiplier, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [adjoint_sum_apply]
  congr 1
  ext n
  simp only [diagonal_apply, smul_smul, NNReal.coe_add]
  rw [← Real.exp_add]
  congr 2
  ring

/-- At time zero damping is the identity on every genuinely convergent family sum. -/
theorem damping_zero_of_hasSum (x : ∀ n, H n) (S : E)
    (hs : HasSum (fun n ↦ J n (x n)) S) : damping hJ 0 S = S := by
  have hd := damping_hasSum hJ 0 x S hs
  simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_smul] at hd
  exact hd.unique hs

/-- Time-zero damping fixes the whole closed family span, without asserting
that this span is the ambient Hilbert space. -/
theorem damping_zero_of_mem_closure (x : E)
    (hx : x ∈ (⨆ n, LinearMap.range (J n).toLinearMap).topologicalClosure) :
    damping hJ 0 x = x := by
  rw [← hJ.range_linearIsometry] at hx
  obtain ⟨y, rfl⟩ := hx
  exact damping_zero_of_hasSum hJ (fun n ↦ y n) _ (hJ.hasSum_linearIsometry y)

omit [∀ n, CompleteSpace (H n)] in
/-- The direct-sum exponential multipliers are strongly continuous. The proof
uses the actual square-summable coefficient energies, with a summable bound
uniform over all nonnegative damping times. -/
theorem continuous_exp_diagonal (x : lp H 2) :
    Continuous (fun r : ℝ≥0 ↦ diagonal (fun n ↦ Real.exp (-((n : ℝ) * r))) (exp_bound r) x) := by
  let D (r : ℝ≥0) := diagonal (fun n ↦ Real.exp (-((n : ℝ) * r))) (exp_bound r) x
  have hs : Summable (fun n ↦ ‖x n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  apply continuous_iff_continuousAt.mpr
  intro s
  have he (r : ℝ≥0) : ‖D r - D s‖ ^ 2 = ∑' n, ‖D r n - D s n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (D r - D s)
  have ht : Filter.Tendsto (fun r : ℝ≥0 ↦ ∑' n, ‖D r n - D s n‖ ^ 2)
      (𝓝 s) (𝓝 (∑' _n : ℕ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hs.mul_left 4)
    · intro n
      have hc : Continuous (fun r : ℝ≥0 ↦ ‖D r n - D s n‖ ^ 2) := by
        dsimp [D]
        simp only [diagonal_apply]
        fun_prop
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
        hc.continuousAt.tendsto (x := s)
    · apply Filter.Eventually.of_forall
      intro r n
      have hb (q : ℝ≥0) : ‖D q n‖ ≤ ‖x n‖ := by
        dsimp [D]
        rw [diagonal_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (exp_bound q n)
      have hd : ‖D r n - D s n‖ ≤ 2 * ‖x n‖ :=
        (norm_sub_le _ _).trans (by linarith [hb r, hb s])
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (D r n - D s n), norm_nonneg (x n)]
  rw [tsum_zero] at ht
  simp_rw [← he] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hroot

/-- Strong continuity on the ambient Hilbert space, hence on the closed family span. -/
theorem continuous_damping_apply (x : E) : Continuous (fun r : ℝ≥0 ↦ damping hJ r x) :=
  hJ.linearIsometry.continuous.comp
    (continuous_exp_diagonal (hJ.linearIsometry.toContinuousLinearMap.adjoint x))

end PAM.OrthogonalDamping
