module
public import BCCK.DiscreteGridFirstExit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # First exit from a one-step drift estimate for a bounded observable -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace BCCK.DiscreteGridObservableExit
open DiscreteMarkovGrid DiscreteGridFirstExit

variable {X : Type*} [MeasurableSpace X]

private theorem integrable_observable (K : Kernel X X) [IsMarkovKernel K]
    (u : X → ℝ) (hu : Measurable u) (hu0 : ∀ y, 0 ≤ u y) (hu1 : ∀ y, u y ≤ 1)
    (z : X) : Integrable u (K z) :=
  (integrable_const (1:ℝ)).mono' hu.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu0 y)]
      exact hu1 y)

private theorem complement_drift (K : Kernel X X) [IsMarkovKernel K]
    (u : X → ℝ) (hu : Measurable u) (hu0 : ∀ y, 0 ≤ u y) (hu1 : ∀ y, u y ≤ 1)
    (b : ℝ) (hb : 0 ≤ b) (hdrift : ∀ z, u z-b ≤ ∫ y, u y ∂K z) (z : X) :
    (∫⁻ y, ENNReal.ofReal (1-u y) ∂K z) ≤
      ENNReal.ofReal (1-u z)+ENNReal.ofReal b := by
  have hI := integrable_observable K u hu hu0 hu1 z
  have hI' : Integrable (fun y ↦ 1-u y) (K z) := (integrable_const 1).sub hI
  rw [← ofReal_integral_eq_lintegral_ofReal hI'
    (Eventually.of_forall fun y ↦ sub_nonneg.mpr (hu1 y)),
    integral_sub (integrable_const 1) hI, integral_const, probReal_univ, one_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (hu1 z)) hb]
  exact ENNReal.ofReal_le_ofReal (by linarith [hdrift z])

/-- A lower drift bound per grid step controls the probability of visiting the
outside set, with the stated initial and outside thresholds. -/
theorem exit_probability_le_of_lower_drift (K : Kernel X X) [IsMarkovKernel K] (x : X)
    (D : Set X) (hD : MeasurableSet D) (u : X → ℝ) (hu : Measurable u)
    (hu0 : ∀ y, 0 ≤ u y) (hu1 : ∀ y, u y ≤ 1)
    (hx : 7/8 ≤ u x) (hDval : ∀ y ∈ D, u y ≤ 1/8)
    (b : ℝ) (hb : 0 ≤ b) (hdrift : ∀ z, u z-b ≤ ∫ y, u y ∂K z) (N : ℕ) :
    (law K x).real (exitEvent D N) ≤ (1/8+(N:ℝ)*b)/(7/8) := by
  let d := fun y ↦ ENNReal.ofReal (1-u y)
  have hd : Measurable d := (measurable_const.sub hu).ennreal_ofReal
  have hval : ∀ y ∈ D, ENNReal.ofReal (7/8) ≤ d y :=
    fun y hy ↦ ENNReal.ofReal_le_ofReal (by linarith [hDval y hy])
  have hB := mul_law_exitEvent_le K x D hD d hd (ENNReal.ofReal b)
    (ENNReal.ofReal (7/8)) (complement_drift K u hu hu0 hu1 b hb hdrift) hval N
  have hNb : 0 ≤ (N:ℝ)*b := mul_nonneg (Nat.cast_nonneg _) hb
  have hR : ENNReal.ofReal (7/8) * law K x (exitEvent D N) ≤
      ENNReal.ofReal (1/8+(N:ℝ)*b) := by
    refine hB.trans ?_
    rw [ENNReal.ofReal_add (by norm_num : 0 ≤ (1:ℝ)/8) hNb,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, nsmul_eq_mul]
    have hdx : d x ≤ ENNReal.ofReal (1/8) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact add_le_add_left hdx _
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (7:ℝ)/8),
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hReal
  apply (le_div_iff₀ (by norm_num : 0 < (7:ℝ)/8)).mpr
  simpa only [mul_comm] using hReal

/-- The absolute one-step drift bound `C * h` gives the first grid-exit bound
through step `N`, without any regularity assumption on paths between grid points. -/
theorem exit_probability_le (K : Kernel X X) [IsMarkovKernel K] (x : X)
    (D : Set X) (hD : MeasurableSet D) (u : X → ℝ) (hu : Measurable u)
    (hu0 : ∀ y, 0 ≤ u y) (hu1 : ∀ y, u y ≤ 1)
    (hx : 7/8 ≤ u x) (hDval : ∀ y ∈ D, u y ≤ 1/8)
    (C h : ℝ) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hdrift : ∀ z, |(∫ y, u y ∂K z)-u z| ≤ C*h) (N : ℕ) :
    (law K x).real (exitEvent D N) ≤ (1/8+(N:ℝ)*C*h)/(7/8) := by
  have hlower (z : X) : u z-C*h ≤ ∫ y, u y ∂K z := by
    have hneg := (abs_le.mp (hdrift z)).1
    linarith
  simpa only [mul_assoc] using
    exit_probability_le_of_lower_drift K x D hD u hu hu0 hu1 hx hDval
      (C*h) (mul_nonneg hC hh) hlower N

end BCCK.DiscreteGridObservableExit
