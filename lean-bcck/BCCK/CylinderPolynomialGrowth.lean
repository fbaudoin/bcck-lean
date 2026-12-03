module
public import BCCK.GaussianLinearStein

/-! # Actual polynomial-growth calculus for cylinder functions

This predicate is exactly a global polynomial norm bound. Concrete sum,
product and bounded-linear-map estimates support the ordinary product rule
in Gaussian cylinder integration by parts.
-/

@[expose] public section
noncomputable section
namespace BCCK.CylinderPolynomialGrowth
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Literal global polynomial growth, with a finite constant chosen before every point. -/
def Growth (f : E → F) : Prop :=
  ∃ (C : ℝ), 0 ≤ C ∧ ∃ k : ℕ, ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k

/-- An ordinary real-constant growth bound already forces a nonnegative constant. -/
theorem of_bound (f : E → F) (C : ℝ) (k : ℕ)
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) : Growth f :=
  ⟨C, (norm_nonneg (f 0)).trans (by simpa using hb 0), k, hb⟩

/-- Every constant function has genuine polynomial growth. -/
theorem constant (c : F) : Growth (fun _ : E ↦ c) := by
  exact ⟨‖c‖, norm_nonneg _, 0, fun _ ↦ by simp⟩

/-- The original identity has degree-one polynomial growth. -/
theorem identity : Growth (fun x : E ↦ x) := by
  exact ⟨1, by norm_num, 1, fun _ ↦ by simp⟩

/-- Genuine sums retain polynomial growth with constants and degrees fixed globally. -/
theorem Growth.add {f g : E → F} (hf : Growth f) (hg : Growth g) :
    Growth (fun x ↦ f x + g x) := by
  obtain ⟨C, hC, k, hb⟩ := hf
  obtain ⟨D, hD, l, hd⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, k + l, fun x ↦ ?_⟩
  have hk := pow_le_pow_right₀ (by linarith [norm_nonneg x] : 1 ≤ 1 + ‖x‖)
    (show k ≤ k + l by omega)
  have hl := pow_le_pow_right₀ (by linarith [norm_nonneg x] : 1 ≤ 1 + ‖x‖)
    (show l ≤ k + l by omega)
  calc
    ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖x‖) ^ k + D * (1 + ‖x‖) ^ l := add_le_add (hb x) (hd x)
    _ ≤ C * (1 + ‖x‖) ^ (k + l) + D * (1 + ‖x‖) ^ (k + l) :=
      add_le_add (mul_le_mul_of_nonneg_left hk hC) (mul_le_mul_of_nonneg_left hl hD)
    _ = _ := by ring

/-- Actual scalar/vector products retain polynomial growth by the norm product estimate. -/
theorem Growth.smul [NormedSpace ℝ F] {f : E → ℝ} {g : E → F}
    (hf : Growth f) (hg : Growth g) : Growth (fun x ↦ f x • g x) := by
  obtain ⟨C, hC, k, hb⟩ := hf
  obtain ⟨D, hD, l, hd⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, k + l, fun x ↦ ?_⟩
  rw [norm_smul]
  calc
    _ ≤ (C * (1 + ‖x‖) ^ k) * (D * (1 + ‖x‖) ^ l) :=
      mul_le_mul (hb x) (hd x) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- Actual scalar products retain polynomial growth. -/
theorem Growth.mul {f g : E → ℝ} (hf : Growth f) (hg : Growth g) :
    Growth (fun x ↦ f x * g x) := by
  simpa only [smul_eq_mul] using hf.smul hg

/-- Every finite scalar power retains genuine polynomial growth. -/
theorem Growth.pow {f : E → ℝ} (hf : Growth f) (n : ℕ) : Growth (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (constant (E := E) (1 : ℝ))
  | succ n hn => simpa only [pow_succ] using hn.mul hf

/-- Every bounded linear image retains polynomial growth. -/
theorem Growth.map {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℝ F]
    {f : E → F} (hf : Growth f) (A : F →L[ℝ] V) : Growth (fun x ↦ A (f x)) := by
  obtain ⟨C, hC, k, hb⟩ := hf
  refine ⟨‖A‖ * C, mul_nonneg (norm_nonneg _) hC, k, fun x ↦ ?_⟩
  calc
    ‖A (f x)‖ ≤ ‖A‖ * ‖f x‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (C * (1 + ‖x‖) ^ k) := mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
    _ = _ := by ring

/-- Every bounded linear pullback retains growth, including singular maps. -/
theorem Growth.comp_linear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℝ E] {f : E → F} (hf : Growth f) (A : V →L[ℝ] E) :
    Growth (fun x ↦ f (A x)) := by
  obtain ⟨C, hC, k, hb⟩ := hf
  refine ⟨C * (1 + ‖A‖) ^ k, by positivity, k, ?_⟩
  exact GaussianLinearStein.growth_comp_linear A f C k hb

end BCCK.CylinderPolynomialGrowth
