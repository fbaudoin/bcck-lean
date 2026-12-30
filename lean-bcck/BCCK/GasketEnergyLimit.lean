module
public import BCCK.GasketCellEnergy
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The actual increasing renormalized cell energies. This constructs an extended energy.
The resistance form, its regularity and its generator are not treated in this file. -/
@[expose] public section
open scoped BigOperators ENNReal
noncomputable section
namespace BCCK.GasketEnergyLimit
open GasketCompactSet GasketCellEnergy

/-- Literal finite-level sum of the three edge energies in every affine cell. -/
def rawEnergy : ℕ → (Plane → ℝ) → ℝ
  | 0, f => boundaryEnergy f
  | n+1, f => ∑ i : Fin 3, rawEnergy n (f ∘ map i)

theorem rawEnergy_nonneg (n : ℕ) (f : Plane → ℝ) : 0 ≤ rawEnergy n f := by
  induction n generalizing f with
  | zero =>
    dsimp [rawEnergy, boundaryEnergy, PAM.GasketHarmonicExtension.boundaryEnergy]
    positivity
  | succ n ih => exact Finset.sum_nonneg (fun i _ ↦ ih (f ∘ map i))

/-- No discarded cells or supplied variational lower bound: it follows cell by cell. -/
theorem rawEnergy_step (n : ℕ) (f : Plane → ℝ) :
    (3/5 : ℝ) * rawEnergy n f ≤ rawEnergy (n+1) f := by
  induction n generalizing f with
  | zero => exact firstEnergy_lower f
  | succ n ih =>
    simp only [rawEnergy, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ ih (f ∘ map i))

/-- The exact continuum renormalization, with no mesh approximation of the values. -/
def energy (n : ℕ) (f : Plane → ℝ) : ℝ := (5/3 : ℝ)^n * rawEnergy n f

theorem energy_nonneg (n : ℕ) (f : Plane → ℝ) : 0 ≤ energy n f :=
  mul_nonneg (pow_nonneg (by norm_num) n) (rawEnergy_nonneg n f)

theorem energy_step (n : ℕ) (f : Plane → ℝ) : energy n f ≤ energy (n+1) f := by
  have h := mul_le_mul_of_nonneg_left (rawEnergy_step n f)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/3) (n+1))
  change (5/3 : ℝ)^n * rawEnergy n f ≤ (5/3 : ℝ)^(n+1) * rawEnergy (n+1) f
  convert h using 1; ring

theorem energy_monotone (f : Plane → ℝ) : Monotone (fun n ↦ energy n f) :=
  monotone_nat_of_le_succ (fun n ↦ energy_step n f)

/-- Actual increasing supremum of the renormalized energies; infinity is retained. -/
def limitEnergy (f : Plane → ℝ) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (energy n f)

theorem energy_le_limit (n : ℕ) (f : Plane → ℝ) :
    ENNReal.ofReal (energy n f) ≤ limitEnergy f := by
  change ENNReal.ofReal (energy n f) ≤ ⨆ k, ENNReal.ofReal (energy k f)
  exact le_iSup (fun k ↦ ENNReal.ofReal (energy k f)) n


/-- Every normal scalar contraction decreases each literal cell energy. -/
theorem rawEnergy_contraction (χ : ℝ → ℝ)
    (hχ : ∀ a b, |χ a - χ b| ≤ |a-b|) (n : ℕ) (f : Plane → ℝ) :
    rawEnergy n (χ ∘ f) ≤ rawEnergy n f := by
  induction n generalizing f with
  | zero =>
    have hsq (a b : ℝ) : (χ a - χ b)^2 ≤ (a-b)^2 := by
      exact (sq_le_sq).mpr (hχ a b)
    dsimp [rawEnergy, boundaryEnergy, PAM.GasketHarmonicExtension.boundaryEnergy,
      Function.comp_def]
    exact add_le_add (add_le_add (hsq _ _) (hsq _ _)) (hsq _ _)
  | succ n ih =>
    simp only [rawEnergy]
    exact Finset.sum_le_sum (fun i _ ↦ ih (f ∘ map i))

theorem limitEnergy_contraction (χ : ℝ → ℝ)
    (hχ : ∀ a b, |χ a - χ b| ≤ |a-b|) (f : Plane → ℝ) :
    limitEnergy (χ ∘ f) ≤ limitEnergy f := by
  apply iSup_le
  intro n
  apply le_trans _ (energy_le_limit n f)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (rawEnergy_contraction χ hχ n f) (pow_nonneg (by norm_num) n))

theorem rawEnergy_const (n : ℕ) (c : ℝ) : rawEnergy n (fun _ ↦ c) = 0 := by
  induction n with
  | zero => simp [rawEnergy, boundaryEnergy, PAM.GasketHarmonicExtension.boundaryEnergy]
  | succ n ih => simpa only [rawEnergy, Function.comp_def, ih] using
      (Finset.sum_const_zero : (∑ _i : Fin 3, (0 : ℝ)) = 0)

theorem limitEnergy_const (c : ℝ) : limitEnergy (fun _ ↦ c) = 0 := by
  simp [limitEnergy, energy, rawEnergy_const]

/-- The actual finite approximating energies are quadratic, with their original normalization. -/
theorem rawEnergy_smul (n : ℕ) (c : ℝ) (f : Plane → ℝ) :
    rawEnergy n (fun x ↦ c * f x) = c^2 * rawEnergy n f := by
  induction n generalizing f with
  | zero =>
    dsimp [rawEnergy, boundaryEnergy, PAM.GasketHarmonicExtension.boundaryEnergy]
    ring
  | succ n ih =>
    simp only [rawEnergy, Function.comp_def, ih, Finset.mul_sum]

theorem limitEnergy_smul (c : ℝ) (f : Plane → ℝ) :
    limitEnergy (fun x ↦ c * f x) = ENNReal.ofReal (c^2) * limitEnergy f := by
  simp only [limitEnergy, energy, rawEnergy_smul, ENNReal.mul_iSup]
  congr 1
  funext n
  rw [mul_left_comm, ENNReal.ofReal_mul (sq_nonneg c)]

theorem rawEnergy_parallelogram (n : ℕ) (f g : Plane → ℝ) :
    rawEnergy n (fun x ↦ f x + g x) + rawEnergy n (fun x ↦ f x - g x) =
      2 * rawEnergy n f + 2 * rawEnergy n g := by
  induction n generalizing f g with
  | zero =>
    dsimp [rawEnergy, boundaryEnergy, PAM.GasketHarmonicExtension.boundaryEnergy]
    ring
  | succ n ih =>
    simp only [rawEnergy, ← Finset.sum_add_distrib, Function.comp_def]
    simp_rw [ih]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]


theorem extended_monotone (f : Plane → ℝ) :
    Monotone (fun n ↦ ENNReal.ofReal (energy n f)) :=
  fun _ _ hij ↦ ENNReal.ofReal_le_ofReal (energy_monotone f hij)

/-- Exact self-similarity already holds at each literal finite approximation. -/
theorem energy_succ (n : ℕ) (f : Plane → ℝ) :
    energy (n+1) f = (5/3 : ℝ) * ∑ i : Fin 3, energy n (f ∘ map i) := by
  simp only [energy, rawEnergy, Finset.mul_sum, pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact self-similarity of the genuine extended limit, including infinite energies. -/
theorem limitEnergy_selfsimilar (f : Plane → ℝ) :
    limitEnergy f = ENNReal.ofReal (5/3 : ℝ) * ∑ i : Fin 3, limitEnergy (f ∘ map i) := by
  have hshift := (extended_monotone f).iSup_nat_add 1
  unfold limitEnergy at *
  rw [← hshift, ENNReal.finsetSum_iSup_of_monotone
    (fun i : Fin 3 ↦ extended_monotone (f ∘ map i)), ENNReal.mul_iSup]
  congr 1
  funext n
  rw [energy_succ, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/3),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ energy_nonneg n (f ∘ map i))]

end BCCK.GasketEnergyLimit
