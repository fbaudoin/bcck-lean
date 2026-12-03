module

public import PAM.GasketInfiniteEnergy

/-! # Resistance-scale oscillation on every actual gasket stage

Every vertex is controlled from the original corner. The three-copy induction
uses the sharp two-corner estimate in the base child and a weighted quadratic
inequality, preserving the resistance factor (5/3)^n.
-/

@[expose] public section
open scoped Classical
noncomputable section
namespace PAM.GasketStageOscillation
open GasketFiniteCells GasketHarmonicExtension GasketResistanceRenormalization
open GasketStageGeometry

/-- Physical cell energy is nonnegative for every real potential. -/
theorem energy_nonneg (n : ℕ) (f : Point → ℝ) : 0 ≤ cellEnergy n f := by
  exact Finset.sum_nonneg (fun _ _ ↦ by unfold boundaryEnergy; positivity)

/-- Each original large corner has the sharp two-electrode energy estimate. -/
theorem corners (n : ℕ) (f : Point → ℝ) :
    (f (shift₁ n) - f 0) ^ 2 ≤ (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ n * cellEnergy n f ∧
    (f (shift₂ n) - f 0) ^ 2 ≤ (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ n * cellEnergy n f := by
  have h := mul_le_mul_of_nonneg_left (stage_lower n f)
    (show (0 : ℝ) ≤ (5 / 3 : ℝ) ^ n by positivity)
  have he : (5 / 3 : ℝ) ^ n * (3 / 5 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rw [← mul_assoc, he, one_mul] at h
  change boundaryEnergy (f 0) (f (shift₁ n)) (f (shift₂ n)) ≤ _ at h
  unfold boundaryEnergy at h
  constructor
  · nlinarith [sq_nonneg (2 * f (shift₂ n) - f 0 - f (shift₁ n))]
  · nlinarith [sq_nonneg (2 * f (shift₁ n) - f 0 - f (shift₂ n))]

/-- The exact weighted square inequality used between two adjacent child copies. -/
theorem weighted_square (a b : ℝ) :
    (a + b) ^ 2 ≤ (5 / 3 : ℝ) * a ^ 2 + (5 / 2 : ℝ) * b ^ 2 := by
  nlinarith [sq_nonneg (2 * a - 3 * b)]

/-- Every actual stage vertex has resistance-scale oscillation from the original corner. -/
theorem from_origin (n : ℕ) (f : Point → ℝ) (x : Point) (hx : x ∈ vertices n) :
    (f x - f 0) ^ 2 ≤ (5 / 3 : ℝ) ^ n * cellEnergy n f := by
  induction n generalizing f x with
  | zero =>
    have hx' : x = 0 ∨ x = e₁ ∨ x = e₂ := by
      simpa [vertices, cells, GasketFiniteCells.corners] using hx
    rcases hx' with rfl | rfl | rfl <;>
      simp only [pow_zero, one_mul, cellEnergy, cells, Finset.sum_singleton, zero_add]
    · unfold boundaryEnergy; nlinarith [sq_nonneg (f e₁ - f 0), sq_nonneg (f e₂ - f 0)]
    · unfold boundaryEnergy; nlinarith [sq_nonneg (f e₂ - f 0), sq_nonneg (f e₂ - f e₁)]
    · unfold boundaryEnergy; nlinarith [sq_nonneg (f e₁ - f 0), sq_nonneg (f e₂ - f e₁)]
  | succ n ih =>
    have h₀ := energy_nonneg n f
    have h₁ := energy_nonneg n (fun z ↦ f (shift₁ n + z))
    have h₂ := energy_nonneg n (fun z ↦ f (shift₂ n + z))
    have hq : 0 ≤ (5 / 3 : ℝ) ^ n := by positivity
    rw [energy_succ, pow_succ (5 / 3 : ℝ)]
    rcases (mem_vertices_succ n x).mp hx with hx | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have h := ih f x hx
      nlinarith [mul_nonneg hq h₀, mul_nonneg hq h₁, mul_nonneg hq h₂]
    · have ha := ih (fun z ↦ f (shift₁ n + z)) y hy
      simp only [add_zero] at ha
      have hb := (corners n f).1
      have hw := weighted_square (f (shift₁ n + y) - f (shift₁ n))
        (f (shift₁ n) - f 0)
      change (f (shift₁ n + y) - f 0) ^ 2 ≤ _
      nlinarith [mul_nonneg hq h₂]
    · have ha := ih (fun z ↦ f (shift₂ n + z)) y hy
      simp only [add_zero] at ha
      have hb := (corners n f).2
      have hw := weighted_square (f (shift₂ n + y) - f (shift₂ n))
        (f (shift₂ n) - f 0)
      change (f (shift₂ n + y) - f 0) ^ 2 ≤ _
      nlinarith [mul_nonneg hq h₁]

/-- Any two vertices of the same actual stage obey the uniform resistance-scale bound. -/
theorem pair (n : ℕ) (f : Point → ℝ) (x y : Point)
    (hx : x ∈ vertices n) (hy : y ∈ vertices n) :
    (f x - f y) ^ 2 ≤ 4 * (5 / 3 : ℝ) ^ n * cellEnergy n f := by
  have hx' := from_origin n f x hx
  have hy' := from_origin n f y hy
  nlinarith [sq_nonneg (f x + f y - 2 * f 0)]

end PAM.GasketStageOscillation
