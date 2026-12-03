module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Scalar optimization of the power testing lower bound

This module concerns real scalars only. The admissible time interval starts
at one, whereas the stationary point is computed on all positive times.
-/

@[expose] public section

noncomputable section

namespace PAM.PowerTestingOptimization

/-- The exact scalar expression in the heat-testing estimate. -/
def value (A B r g T : ℝ) : ℝ := A * g / 2 * T ^ (-r) - B / T

/-- The positive stationary time, before the constraint T ≥ 1 is imposed. -/
def time (A B r g : ℝ) : ℝ := (2 * B / (A * r * g)) ^ (1 / (1 - r))

theorem time_pos (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hg : 0 < g) : 0 < time A B r g := by
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The admissibility threshold has exactly the manuscript normalization. -/
theorem one_le_time_iff (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) :
    1 ≤ time A B r g ↔ g ≤ 2 * B / (A * r) := by
  have hu : 0 < 1 / (1 - r) := by positivity
  have hb : 0 < 2 * B / (A * r * g) := by positivity
  change 1 ≤ (2 * B / (A * r * g)) ^ (1 / (1 - r)) ↔ _
  rw [show (1 ≤ (2 * B / (A * r * g)) ^ (1 / (1 - r))) ↔
    1 ≤ 2 * B / (A * r * g) by
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow_iff zero_le_one hb.le hu)]
  rw [le_div_iff₀ (by positivity : 0 < A * r * g), le_div_iff₀ (by positivity : 0 < A * r)]
  constructor <;> intro h <;> nlinarith

/-- The complementary threshold, including equality at time one. -/
theorem time_le_one_iff (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) :
    time A B r g ≤ 1 ↔ 2 * B / (A * r) ≤ g := by
  have hu : 0 < 1 / (1 - r) := by positivity
  have hb : 0 < 2 * B / (A * r * g) := by positivity
  change (2 * B / (A * r * g)) ^ (1 / (1 - r)) ≤ 1 ↔ _
  rw [show (2 * B / (A * r * g)) ^ (1 / (1 - r)) ≤ 1 ↔
    2 * B / (A * r * g) ≤ 1 by
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow_iff hb.le zero_le_one hu)]
  rw [div_le_one (by positivity : 0 < A * r * g),
    div_le_iff₀ (by positivity : 0 < A * r)]
  constructor <;> intro h <;> nlinarith

/-- The stationary time satisfies the exact balance equation. -/
theorem time_balance (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) :
    B / time A B r g = A * g / 2 * r * time A B r g ^ (-r) := by
  have ht := time_pos A B r g hA hB hr hg
  have hp : time A B r g ^ (1 - r) = 2 * B / (A * r * g) := by
    unfold time
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * B / (A * r * g)),
      one_div_mul_cancel (by linarith : 1 - r ≠ 0), Real.rpow_one]
  have hp' : time A B r g * time A B r g ^ (-r) = 2 * B / (A * r * g) := by
    calc
      _ = time A B r g ^ (1 - r) := by
        rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
      _ = _ := hp
  apply (div_eq_iff ht.ne').mpr
  have hn : A * r * g ≠ 0 := by positivity
  have hh := (eq_div_iff hn).mp hp'
  nlinarith

/-- Exact substitution at the unconstrained stationary time. -/
theorem value_time (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) :
    value A B r g (time A B r g) =
      (1 - r) * (A * g / 2) ^ (1 / (1 - r)) * (r / B) ^ (r / (1 - r)) := by
  have ha : 0 < A * g / 2 := by positivity
  have hd : 0 < r / B := by positivity
  have hn : 1 - r ≠ 0 := by linarith
  have hb : 0 < 2 * B / (A * r * g) := by positivity
  have hbase : 2 * B / (A * r * g) = ((A * g / 2) * (r / B))⁻¹ := by
    field_simp
  have hp : time A B r g ^ (-r) =
      (A * g / 2) ^ (r / (1 - r)) * (r / B) ^ (r / (1 - r)) := by
    unfold time
    rw [← Real.rpow_mul hb.le, hbase, ← Real.rpow_neg_eq_inv_rpow,
      show -(1 / (1 - r) * -r) = r / (1 - r) by ring,
      Real.mul_rpow ha.le hd.le]
  have he : 1 / (1 - r) = 1 + r / (1 - r) := by field_simp; ring
  unfold value
  rw [time_balance A B r g hA hB hr hr1 hg, hp,
    he, Real.rpow_add ha, Real.rpow_one]
  ring

/-- The stationary point is an actual global maximizer on all positive times. -/
theorem value_le_value_time (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) (T : ℝ) (hT : 0 < T) :
    value A B r g T ≤ value A B r g (time A B r g) := by
  have ht := time_pos A B r g hA hB hr hg
  have hy : 0 ≤ time A B r g / T := by positivity
  have hh := rpow_one_add_le_one_add_mul_self
    (s := time A B r g / T - 1) (by linarith) hr.le hr1.le
  rw [show 1 + (time A B r g / T - 1) = time A B r g / T by ring] at hh
  have hp : time A B r g ^ (-r) * (time A B r g / T) ^ r = T ^ (-r) := by
    rw [Real.div_rpow ht.le hT.le, Real.rpow_neg ht.le, Real.rpow_neg hT.le]
    field_simp
  have hd : B / T = (B / time A B r g) * (time A B r g / T) := by
    field_simp
  have hc : 0 ≤ (A * g / 2) * time A B r g ^ (-r) := by positivity
  have h := mul_le_mul_of_nonneg_left hh hc
  unfold value
  rw [← hp, hd, time_balance A B r g hA hB hr hr1 hg]
  nlinarith

/-- When the stationary time is below one, time one gives the linear branch. -/
theorem value_one_lower (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) (ht : time A B r g ≤ 1) :
    (1 - r) * A * g / 2 ≤ value A B r g 1 := by
  have hthreshold := (time_le_one_iff A B r g hA hB hr hr1 hg).mp ht
  have hh := (div_le_iff₀ (by positivity : 0 < A * r)).mp hthreshold
  simp only [value, Real.one_rpow, mul_one, div_one]
  nlinarith

/-- Above the threshold, time one is the actual constrained maximizer. -/
theorem value_le_value_one (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) (ht : time A B r g ≤ 1)
    (T : ℝ) (hT : 1 ≤ T) : value A B r g T ≤ value A B r g 1 := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hy : 0 < T⁻¹ := inv_pos.mpr hTpos
  have hy1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hh := rpow_one_add_le_one_add_mul_self (s := T⁻¹ - 1) (by linarith) hr.le hr1.le
  rw [show 1 + (T⁻¹ - 1) = T⁻¹ by ring, ← Real.rpow_neg_eq_inv_rpow] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A * g / 2)
  have hthreshold := (time_le_one_iff A B r g hA hB hr hr1 hg).mp ht
  have hb : B ≤ A * g / 2 * r := by
    have h := (div_le_iff₀ (by positivity : 0 < A * r)).mp hthreshold
    nlinarith
  have hsign := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hy1)
  simp only [value, Real.one_rpow, mul_one, div_eq_mul_inv]
  nlinarith

/-- A positive constant independent of the coupling. -/
def constant (A B r : ℝ) : ℝ :=
  min ((1 - r) * (A / 2) ^ (1 / (1 - r)) * (r / B) ^ (r / (1 - r)))
    ((1 - r) * A / 2)

theorem constant_pos (A B r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) : 0 < constant A B r := by
  unfold constant
  apply lt_min <;> positivity

/-- The two regimes give an actual admissible time for every positive coupling. -/
theorem exists_time_lower (A B r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (g : ℝ) (hg : 0 < g) :
    ∃ T : ℝ, 1 ≤ T ∧ constant A B r * min (g ^ (1 / (1 - r))) g ≤ value A B r g T := by
  have hc := (constant_pos A B r hA hB hr hr1).le
  by_cases ht : 1 ≤ time A B r g
  · refine ⟨time A B r g, ht, ?_⟩
    rw [value_time A B r g hA hB hr hr1 hg]
    have hp : (A * g / 2) ^ (1 / (1 - r)) =
        (A / 2) ^ (1 / (1 - r)) * g ^ (1 / (1 - r)) := by
      rw [show A * g / 2 = (A / 2) * g by ring, Real.mul_rpow (by positivity) hg.le]
    rw [hp]
    have hh := (mul_le_mul_of_nonneg_left (min_le_left (g ^ (1 / (1 - r))) g) hc).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hg.le _))
    convert hh using 1; ring
  · refine ⟨1, le_rfl, ?_⟩
    have hh := (mul_le_mul_of_nonneg_left (min_le_right (g ^ (1 / (1 - r))) g) hc).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hg.le)
    have hv := value_one_lower A B r g hA hB hr hr1 hg (le_of_not_ge ht)
    exact hh.trans (by convert hv using 1; ring)

/-- The set whose supremum occurs in the manuscript is genuinely bounded above. -/
theorem bounded_values (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hg : 0 < g) :
    BddAbove {v : ℝ | ∃ T : ℝ, 1 ≤ T ∧ v = value A B r g T} := by
  refine ⟨A * g / 2, ?_⟩
  rintro v ⟨T, hT, rfl⟩
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos hT (neg_nonpos.mpr hr.le)
  have hmain := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ A * g / 2)
  have hdiv : 0 ≤ B / T := by positivity
  unfold value
  nlinarith

/-- Exact constrained supremum on the admissible stationary-time branch. -/
theorem sup_eq_value_time (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) (ht : 1 ≤ time A B r g) :
    sSup {v : ℝ | ∃ T : ℝ, 1 ≤ T ∧ v = value A B r g T} =
      value A B r g (time A B r g) := by
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨value A B r g 1, 1, le_rfl, rfl⟩
    rintro v ⟨T, hT, rfl⟩
    exact value_le_value_time A B r g hA hB hr hr1 hg T (lt_of_lt_of_le zero_lt_one hT)
  · exact le_csSup (bounded_values A B r g hA hB hr hg) ⟨time A B r g, ht, rfl⟩

/-- Exact constrained supremum on the time-one branch. -/
theorem sup_eq_value_one (A B r g : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < g) (ht : time A B r g ≤ 1) :
    sSup {v : ℝ | ∃ T : ℝ, 1 ≤ T ∧ v = value A B r g T} = value A B r g 1 := by
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨value A B r g 1, 1, le_rfl, rfl⟩
    rintro v ⟨T, hT, rfl⟩
    exact value_le_value_one A B r g hA hB hr hr1 hg ht T hT
  · exact le_csSup (bounded_values A B r g hA hB hr hg) ⟨1, le_rfl, rfl⟩

/-- The precise all-coupling scalar lower envelope for the constrained supremum. -/
theorem lower_sup (A B r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) (g : ℝ) (hg : 0 < g) :
    constant A B r * min (g ^ (1 / (1 - r))) g ≤
      sSup {v : ℝ | ∃ T : ℝ, 1 ≤ T ∧ v = value A B r g T} := by
  obtain ⟨T, hT, hl⟩ := exists_time_lower A B r hA hB hr hr1 g hg
  exact hl.trans (le_csSup (bounded_values A B r g hA hB hr hg) ⟨T, hT, rfl⟩)

/-- Existential formulation with the quantifier on the constant before the coupling. -/
theorem exists_constant_lower_sup (A B r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 < g → c * min (g ^ (1 / (1 - r))) g ≤
      sSup {v : ℝ | ∃ T : ℝ, 1 ≤ T ∧ v = value A B r g T} :=
  ⟨constant A B r, constant_pos A B r hA hB hr hr1,
    lower_sup A B r hA hB hr hr1⟩

end PAM.PowerTestingOptimization
