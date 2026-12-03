module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # BCCK Sobolev and noise parameters

Exact algebraic consequences of `not:parameters`, `eq:alpha-range` and
`eq:parameter-inequalities` in the supplied BCCK source. Here `α` is the
paper's Sobolev order; no graph fractional parameter is identified with it.
The white-noise endpoint is characterized separately from positive order.
-/

@[expose] public section

noncomputable section

namespace BCCK.Parameters

/-- The BCCK noise admissibility range, with no dimensional hypotheses bundled in. -/
def Admissible (dh dw α : ℝ) : Prop :=
  0 ≤ α ∧ α < dh / (2 * dw) ∧ dh / (2 * dw) - 1 / 2 < α

/-- The dimensionless exponent governing time integrability and moment growth. -/
def timeOrder (dh dw α : ℝ) : ℝ := 1 + 2 * α - dh / dw

/-- The positive singularity exponent of the spatial covariance. -/
def spatialDeficit (dh dw α : ℝ) : ℝ := dh - 2 * α * dw

variable {dh dw α : ℝ}

/-- A division normalization used to keep the factor two exact. -/
theorem twice_half_ratio (hdw : 0 < dw) : 2 * (dh / (2 * dw)) = dh / dw := by
  field_simp

/-- The source's parameter range equals its abstract's three inequalities. -/
theorem admissible_iff (hdw : 0 < dw) :
    Admissible dh dw α ↔ 0 ≤ 2 * α ∧ 2 * α < dh / dw ∧ dh / dw < 1 + 2 * α := by
  have heq := twice_half_ratio (dh := dh) hdw
  unfold Admissible
  constructor
  · rintro ⟨ha, hu, hl⟩
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨ha, hu, hl⟩
    constructor
    · linarith
    constructor <;> linarith

/-- The dimensionless time exponent is strictly between zero and one. -/
theorem timeOrder_bounds (hdw : 0 < dw) (h : Admissible dh dw α) :
    0 < timeOrder dh dw α ∧ timeOrder dh dw α < 1 := by
  obtain ⟨_, hu, hl⟩ := (admissible_iff hdw).mp h
  unfold timeOrder
  constructor <;> linarith

/-- Exact dimensional conversion between the two source exponents. -/
theorem timeOrder_mul_walk (hdw : 0 < dw) :
    timeOrder dh dw α * dw = dw - spatialDeficit dh dw α := by
  unfold timeOrder spatialDeficit
  field_simp
  ring

/-- The spatial covariance singularity exponent is strictly between zero and walk dimension. -/
theorem spatialDeficit_bounds (hdw : 0 < dw) (h : Admissible dh dw α) :
    0 < spatialDeficit dh dw α ∧ spatialDeficit dh dw α < dw := by
  obtain ⟨_, hu, hl⟩ := (admissible_iff hdw).mp h
  have hu' := (lt_div_iff₀ hdw).mp hu
  have hl' := (div_lt_iff₀ hdw).mp hl
  unfold spatialDeficit
  constructor <;> nlinarith

/-- White noise is admissible exactly in the strictly recurrent dimension regime. -/
theorem white_admissible_iff (hdh : 0 < dh) (hdw : 0 < dw) :
    Admissible dh dw 0 ↔ dh < dw := by
  rw [admissible_iff hdw]
  have hratio : 0 < dh / dw := div_pos hdh hdw
  simp only [mul_zero, add_zero]
  exact ⟨fun h ↦ (div_lt_one hdw).mp h.2.2,
    fun h ↦ ⟨le_refl 0, hratio, (div_lt_one hdw).mpr h⟩⟩

/-- The denominator of the source's growth exponent is positive. -/
theorem growth_denominator_pos (hdw : 0 < dw) (h : Admissible dh dw α) :
    0 < (1 + 2 * α) * dw - dh := by
  have ht := (timeOrder_bounds hdw h).1
  have heq := timeOrder_mul_walk (dh := dh) (α := α) hdw
  unfold spatialDeficit at heq
  nlinarith [mul_pos ht hdw]

/-- The growth exponent is precisely the reciprocal of the time-integrability order. -/
theorem growth_exponent_eq (hdw : 0 < dw) :
    dw / ((1 + 2 * α) * dw - dh) = (timeOrder dh dw α)⁻¹ := by
  unfold timeOrder
  field_simp

end BCCK.Parameters
