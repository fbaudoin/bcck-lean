module
public import BCCK.GasketFormMultiplier
public import BCCK.GasketCellFormLimit

/-! # Exponential multiplication on the actual form and ambient L² -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketExponentialMultiplier
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketRegularDirichletForm GasketFormMultiplier GasketCellFormLimit

local notation "μ" => normalized
local notation "E" => GasketInfiniteEnergy.energy

variable (ψ : C(Space,ℝ)) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ x, |ψ x| ≤ L)

def weight (a : ℝ) : C(Space,ℝ) :=
  ⟨fun x ↦ Real.exp (a*ψ x), Real.continuous_exp.comp (continuous_const.mul ψ.continuous)⟩

include hb in
theorem weight_bound (a : ℝ) (x : Space) :
    |weight ψ a x| ≤ Real.exp (|a| * L) := by
  change |Real.exp (a*ψ x)| ≤ _
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))

include hL hb in
theorem weight_finite (hE : E ψ < ∞) (a : ℝ) : E (weight ψ a) < ∞ := by
  apply energy_exp_finite (fun x ↦ a*ψ x) (|a| * L) (mul_nonneg (abs_nonneg _) hL)
  · intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  · change E (a • (ψ : Space → ℝ)) < ∞
    rw [GasketInfiniteEnergyQuadratic.energy_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE

def operator (a : ℝ) :=
  BoundedRealL2Multiplier.operator μ (weight ψ a) (weight ψ a).continuous.measurable
    (Real.exp (|a| * L)) (Real.exp_pos _).le (weight_bound ψ L hb a)

def onForm (hE : E ψ < ∞) (a : ℝ) (u : Domain) : Domain :=
  act (weight ψ a) (weight ψ a).continuous (Real.exp (|a| * L))
    (Real.exp_pos _).le (weight_bound ψ L hb a) (weight_finite ψ L hL hb hE a) u

theorem onForm_inclusion (hE : E ψ < ∞) (a : ℝ) (u : Domain) :
    inclusion (onForm ψ L hL hb hE a u) = operator ψ L hb a (inclusion u) := rfl

theorem onForm_profile (hE : E ψ < ∞) (a : ℝ) (u : Domain) (x : Space) :
    profile (onForm ψ L hL hb hE a u) x = Real.exp (a*ψ x)*profile u x :=
  congrFun (values_act (weight ψ a) (weight ψ a).continuous (Real.exp (|a| * L))
    (Real.exp_pos _).le (weight_bound ψ L hb a) (weight_finite ψ L hL hb hE a) u) x

theorem symmetric (a : ℝ) (f g : Lp ℝ (2:ℝ≥0∞) μ) :
    inner ℝ (operator ψ L hb a f) g = inner ℝ f (operator ψ L hb a g) :=
  BoundedRealL2Multiplier.symmetric _ _ _ _ _ _ _ _

theorem cancel (a : ℝ) (f : Lp ℝ (2:ℝ≥0∞) μ) :
    operator ψ L hb (-a) (operator ψ L hb a f) = f := by
  apply Lp.ext
  have h (b : ℝ) (g : Lp ℝ (2:ℝ≥0∞) μ) :
      (operator ψ L hb b g : Space → ℝ) =ᵐ[μ] fun x ↦ Real.exp (b*ψ x)*g x :=
    BoundedRealL2Multiplier.operator_ae _ _ _ _ _ _ _
  filter_upwards [h (-a) (operator ψ L hb a f),h a f] with x hx hy
  rw [hx,hy,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]

theorem cancel_onForm (hE : E ψ < ∞) (a : ℝ) (u : Domain) :
    onForm ψ L hL hb hE (-a) (onForm ψ L hL hb hE a u) = u := by
  apply inclusion_injective
  simp only [onForm_inclusion,cancel]

end BCCK.GasketExponentialMultiplier
