module
public import BCCK.SubGaussianKernelBounds
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The genuine sub-Gaussian heat profile minorization used in the Lyapunov proof -/
@[expose] public section
open Filter
open scoped NNReal Topology
noncomputable section
namespace BCCK.HeatProfileMinorization

variable {X : Type*} [MetricSpace X]

/-- Exact metric power bound at the source profile comparison. -/
theorem dist_rpow_le (a b o : X) (γ : ℝ) (hγ : 1 ≤ γ) :
    dist a b ^ γ ≤ 2^(γ-1)*(dist a o^γ+dist b o^γ) := by
  refine (Real.rpow_le_rpow dist_nonneg (dist_triangle_right a b o) (zero_le_one.trans hγ)).trans ?_
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
    (⟨dist a o,dist_nonneg⟩ : ℝ≥0) (⟨dist b o,dist_nonneg⟩ : ℝ≥0) hγ

/-- The exact stretched-exponential separation in the source kernel. -/
theorem scale (d t dw q : ℝ) (hd : 0 ≤ d) (ht : 0 < t) :
    (d^dw/t)^q = d^(dw*q)/t^q := by
  rw [Real.div_rpow (Real.rpow_nonneg hd _) ht.le,Real.rpow_mul hd]

variable (k : ℝ → X → X → ℝ) (r dw q c C : ℝ)
  (hq : 0 < q) (hγ : 1 ≤ dw*q) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^q)) ≤ k t x y)
  (hu : ∀ t > 0, ∀ x y, k t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^q)))

include hq hγ hc hC hl hu in
/-- The original kernel dominates a product of its original heat profiles after a fixed time shift. -/
theorem exists_product_minorization (σ : ℝ) (hσ : 0 < σ) (o : X) :
    ∃ L > 1, ∃ m > 0, ∀ z y, m*k σ o z*k σ o y ≤ k L z y := by
  let a := C*2^(dw*q-1)
  have hσq := Real.rpow_pos_of_pos hσ q
  obtain ⟨L,hL,hLq⟩ : ∃ L : ℝ, 1 < L ∧ a*σ^q/c ≤ L^q := by
    have ht : ∀ᶠ t : ℝ in atTop, a*σ^q/c ≤ t^q :=
      (tendsto_rpow_atTop hq).eventually (eventually_ge_atTop _)
    exact ((eventually_gt_atTop (1:ℝ)).and ht).exists
  have hLp : 0 < L := zero_lt_one.trans hL
  have hLq' := Real.rpow_pos_of_pos hLp q
  have hratio : a/L^q ≤ c/σ^q := by
    have hh := (div_le_iff₀ hc).mp hLq
    apply (div_le_div_iff₀ hLq' hσq).mpr
    linarith
  let A := C*σ^(-r)
  have hA : 0 < A := mul_pos hC (Real.rpow_pos_of_pos hσ _)
  let B := c*L^(-r)
  have hB : 0 < B := mul_pos hc (Real.rpow_pos_of_pos hLp _)
  let m := B/(A*A)
  refine ⟨L,hL,m,div_pos hB (mul_pos hA hA),?_⟩
  intro z y
  let Dz := dist z o ^ (dw*q)
  let Dy := dist y o ^ (dw*q)
  have hDz : 0 ≤ Dz := Real.rpow_nonneg dist_nonneg _
  have hDy : 0 ≤ Dy := Real.rpow_nonneg dist_nonneg _
  have nz : 0 ≤ k σ o z :=
    (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hσ.le _)) (Real.exp_pos _).le).trans (hl σ hσ o z)
  have ny : 0 ≤ k σ o y :=
    (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hσ.le _)) (Real.exp_pos _).le).trans (hl σ hσ o y)
  have hUz : k σ o z ≤ A*Real.exp (-(c*Dz/σ^q)) := by
    rw [mul_div_assoc,← scale (dist z o) σ dw q dist_nonneg hσ,dist_comm z o]
    exact hu σ hσ o z
  have hUy : k σ o y ≤ A*Real.exp (-(c*Dy/σ^q)) := by
    rw [mul_div_assoc,← scale (dist y o) σ dw q dist_nonneg hσ,dist_comm y o]
    exact hu σ hσ o y
  have hdist := dist_rpow_le z y o (dw*q) hγ
  have hExp : C*(dist z y ^ dw/L)^q ≤ c*Dz/σ^q+c*Dy/σ^q := by
    rw [scale _ _ _ _ dist_nonneg hLp,← mul_div_assoc]
    calc
      _ ≤ C*(2^(dw*q-1)*(Dz+Dy))/L^q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hC.le) hLq'.le
      _ = (a/L^q)*(Dz+Dy) := by dsimp [a]; ring
      _ ≤ (c/σ^q)*(Dz+Dy) := mul_le_mul_of_nonneg_right hratio (add_nonneg hDz hDy)
      _ = _ := by ring
  have hprod : k σ o z*k σ o y ≤
      (A*Real.exp (-(c*Dz/σ^q)))*(A*Real.exp (-(c*Dy/σ^q))) :=
    mul_le_mul hUz hUy ny (mul_nonneg hA.le (Real.exp_pos _).le)
  calc
    _ ≤ m*((A*Real.exp (-(c*Dz/σ^q)))*(A*Real.exp (-(c*Dy/σ^q)))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (div_nonneg hB.le (mul_nonneg hA.le hA.le))
    _ = B*Real.exp (-(c*Dz/σ^q+c*Dy/σ^q)) := by
      rw [neg_add,Real.exp_add]
      dsimp [m]
      field_simp [hA.ne']
    _ ≤ B*Real.exp (-(C*(dist z y ^ dw/L)^q)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hExp)) hB.le
    _ ≤ k L z y := hl L hLp z y

end BCCK.HeatProfileMinorization
