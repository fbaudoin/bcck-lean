module

public import PAM.PicardLiteralLp
public import PAM.HeatKernelMass
public import PAM.HeatKernelComparison
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Static summable majorants for literal heat chains

Finite-time literal kernels are dominated by a fixed n-step original transition
weight. This supplies unconditional spatial convergence without imposing any
countability on vertices or replacing the original covariance by an operator.
The exponential bound here is only a deterministic convergence majorant.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.PicardLiteralBounds

variable {V : Type*} (G : LocallyFiniteGraph.WeightedGraph V)

/-- A fixed n-step Markov weight on actual finite vertex tuples. -/
def weight (T : ℝ≥0) : (n : ℕ) → (Fin n → V) → V → ℝ
  | 0, _, _ => 1
  | n + 1, y, x => G.heatTransitionKernel T x (y (Fin.last n)) *
    weight T n (fun i ↦ y i.castSucc) (y (Fin.last n))

/-- Every static heat-chain weight is nonnegative. -/
theorem weight_nonneg (T : ℝ≥0) (n : ℕ) (y : Fin n → V) (x : V) :
    0 ≤ weight G T n y x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    exact mul_nonneg (G.heatTransitionKernel_nonneg T T.coe_nonneg _ _) (ih _ _)

/-- The static heat weights are genuinely summable over arbitrary vertex tuples. -/
theorem summable_weight (T : ℝ≥0) (n : ℕ) (x : V) :
    Summable (fun y : Fin n → V ↦ weight G T n y x) ∧
      (∑' y : Fin n → V, weight G T n y x) = 1 := by
  induction n generalizing x with
  | zero =>
    let : Fintype (Fin 0 → V) := Fintype.ofSubsingleton (Fin.elim0 : Fin 0 → V)
    exact ⟨(hasSum_fintype _).summable, by simp [weight]⟩
  | succ n ih =>
    let w : V × (Fin n → V) → ℝ := fun p ↦
      G.heatTransitionKernel T x p.1 * weight G T n p.2 p.1
    have hw : Summable w := by
      apply (summable_prod_of_nonneg (fun p ↦ mul_nonneg
        (G.heatTransitionKernel_nonneg T T.coe_nonneg x p.1)
        (weight_nonneg G T n p.2 p.1))).mpr
      constructor
      · intro z
        change Summable (fun y : Fin n → V ↦ G.heatTransitionKernel T x z * weight G T n y z)
        exact (ih z).1.mul_left _
      · simp_rw [tsum_mul_left, (ih _).2, mul_one]
        exact G.summable_heatKernel_mass T T.coe_nonneg x
    have he : (fun p : V × (Fin n → V) ↦ weight G T (n + 1)
        (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ V) p) x) = w := by
      funext p
      simp only [Fin.snocEquiv_apply, weight, Fin.snoc_last, Fin.snoc_castSucc, w]
    have hs : Summable (fun y : Fin (n + 1) → V ↦ weight G T (n + 1) y x) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ V)).summable_iff]
      change Summable (fun p : V × (Fin n → V) ↦ weight G T (n + 1)
        (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ V) p) x)
      rw [he]
      exact hw
    refine ⟨hs, ?_⟩
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ V)).tsum_eq, he, hw.tsum_prod]
    simp only [w, tsum_mul_left, (ih _).2, mul_one]
    exact G.tsum_heatKernel_mass T T.coe_nonneg x

/-- Every nonnegative-time coefficient on a bounded horizon is controlled by
one fixed original transition row. -/
theorem transition_le_static (T : ℝ≥0) (r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T) (x y : V) :
    G.heatTransitionKernel r x y ≤ Real.exp T * G.heatTransitionKernel T x y := by
  have h := mul_le_mul_of_nonneg_right
    (G.heatKernel_time_comparison r T hr hrT x y) (G.mass_pos y).le
  change G.heatKernel r x y * G.mass y ≤ _ at h
  calc
    _ ≤ Real.exp ((T : ℝ) - r) * G.heatTransitionKernel T x y := by
      simpa only [LocallyFiniteGraph.WeightedGraph.heatTransitionKernel,
        LocallyFiniteGraph.WeightedGraph.mass, mul_assoc] using h
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_self _ hr))
      (G.heatTransitionKernel_nonneg T T.coe_nonneg x y)

/-- Uniform static domination of every actual chronological physical heat chain.
No random-variable preimage or additional spatial assumption enters this bound. -/
theorem abs_physicalAmplitude_le (β : ℝ) (f : G.Bounded) (T : ℝ≥0) (n : ℕ)
    (s : Fin n → ℝ≥0) (y : Fin n → V) (t : ℝ≥0) (htT : t ≤ T) (x : V)
    (hs : s ∈ PicardLiteralKernel.simplex n t) :
    |PicardLiteralKernel.physicalAmplitude G β f n s y t x| ≤
      |β| ^ n * ‖f‖ * Real.exp ((n : ℝ) * T) * weight G T n y x := by
  induction n generalizing t x with
  | zero =>
    simp only [PicardLiteralKernel.physicalAmplitude, pow_zero, one_mul, Nat.cast_zero,
      zero_mul, Real.exp_zero, mul_one, weight]
    exact (Complex.abs_re_le_norm _).trans (G.norm_boundedHeatOperator_apply_apply_le t f x)
  | succ n ih =>
    have hsplit := (PicardLiteralKernel.mem_simplex_succ_iff n t s).mp hs
    have hr : 0 ≤ (t : ℝ) - s (Fin.last n) := sub_nonneg.mpr hsplit.1.2.le
    have hrT : (t : ℝ) - s (Fin.last n) ≤ T :=
      (sub_le_self _ (s (Fin.last n)).coe_nonneg).trans htT
    have hπ := G.heatTransitionKernel_nonneg ((t : ℝ) - s (Fin.last n)) hr x (y (Fin.last n))
    have hpc := transition_le_static G T _ hr hrT x (y (Fin.last n))
    have hi := ih (fun i ↦ s i.castSucc) (fun i ↦ y i.castSucc) (s (Fin.last n))
      (hsplit.1.2.le.trans htT) (y (Fin.last n)) hsplit.2
    rw [PicardLiteralKernel.physicalAmplitude, abs_mul, abs_mul, abs_of_nonneg hπ]
    calc
      _ ≤ |β| * (Real.exp T * G.heatTransitionKernel T x (y (Fin.last n))) *
          (|β| ^ n * ‖f‖ * Real.exp ((n : ℝ) * T) *
            weight G T n (fun i ↦ y i.castSucc) (y (Fin.last n))) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hpc (abs_nonneg β)
        · exact hi
        · exact abs_nonneg _
        · exact mul_nonneg (abs_nonneg β) (mul_nonneg (Real.exp_pos _).le
            (G.heatTransitionKernel_nonneg T T.coe_nonneg _ _))
      _ = _ := by
        rw [weight, pow_succ, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul, Real.exp_add]
        ring

end PAM.PicardLiteralBounds
