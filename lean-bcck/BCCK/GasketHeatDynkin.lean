module
public import BCCK.AssociatedFormDynkin
public import BCCK.GasketCanonicalHeat

/-! # All-point drift bounds for bounded form-valued weak generator profiles -/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatDynkin
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketHeatEvaluation GasketHeatPointEvaluation GasketCanonicalHeat

local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "μ" => normalized
local notation "j" => inclusion
local notation "B" => formAction S

/-- The action of the probability kernel contracts bounded continuous form profiles. -/
theorem eval_norm_le (t : ℝ≥0) (x : Space) (u : Domain) (C : ℝ)
    (hC : ∀ y, ‖evaluation y u‖ ≤ C) : ‖evaluation x (B t u)‖ ≤ C := by
  rcases eq_or_ne t 0 with rfl | hn
  · have hz : B 0 u = u := AssociatedFormContinuity.zero j inclusion_injective
        (S).operator (S).continuous_orbit (S).contraction (S).symmetric (S).add (S).zero (S).associated u
    rw [hz]
    exact hC x
  have ht : 0 < t := pos_iff_ne_zero.mpr hn
  have hI := integrable_row (t:ℝ) ht x
  have hae : ∀ᵐ y ∂μ, ‖(j u : Space → ℝ) y‖ ≤ C :=
    (evaluation_ae u).mono (fun y hy ↦ hy ▸ hC y)
  have hf : Integrable (fun y ↦ kernel t x y * (j u) y) μ :=
    (PAM.L2Pairing.integrable_mul (ClosedFormHeatKernel.row μ evaluation (GasketHeatKernel.lift S) t ht x) (j u)).congr
      ((row_ae S t ht x).mono (fun y hy ↦ congrArg (fun r : ℝ ↦ r * (j u) y) hy))
  rw [← integral_eq_form_action S t ht x u]
  calc
    _ ≤ ∫ y, ‖kernel t x y * (j u) y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, kernel t x y * C ∂μ := by
      apply integral_mono_ae hf.norm (hI.mul_const C)
      filter_upwards [hae] with y hy
      have hp := nonnegative_kernel (t:ℝ) ht x y
      rw [norm_mul,Real.norm_eq_abs (kernel t x y),abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left hy hp
    _ = C := by rw [integral_mul_const,integral_one (t:ℝ) ht x,one_mul]

/-- The kernel's true orbit has pointwise drift bounded by the original form
profile of its weak generator. -/
theorem displacement_le (u v : Domain) (h : ClosedFormAssociation.WeakGraph j (j u) (j v))
    (C : ℝ) (hC : ∀ y, ‖evaluation y v‖ ≤ C) (t : ℝ≥0) (x : Space) :
    ‖evaluation x (B t u)-evaluation x u‖ ≤ C*(t:ℝ) := by
  have hI := AssociatedFormDynkin.orbit_integral j inclusion_injective (S).operator
    (S).continuous_orbit (S).contraction (S).symmetric (S).add (S).zero (S).associated u v h t
  have hc : Continuous (fun s : ℝ ↦ B s.toNNReal v) :=
    AssociatedFormDynkin.form_orbit_continuous j inclusion_injective (S).operator
      (S).continuous_orbit (S).contraction (S).symmetric (S).add (S).zero (S).associated v
  have hi : IntervalIntegrable (fun s : ℝ ↦ B s.toNNReal v) volume 0 (t:ℝ) :=
    hc.intervalIntegrable _ _
  have he := congrArg (evaluation x) hI
  rw [← (evaluation x).intervalIntegral_comp_comm hi,map_sub] at he
  rw [← he]
  have Hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (t:ℝ)) (fun s _ ↦ eval_norm_le s.toNNReal x v C hC)
  rwa [sub_zero,abs_of_nonneg (show 0 ≤ (t:ℝ) from t.property)] at Hb

end BCCK.GasketHeatDynkin
