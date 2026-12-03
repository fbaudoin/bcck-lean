module
public import BCCK.GasketHeatLocalLower

/-! # Spatial oscillation in both coordinates of the actual gasket heat kernel -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatKernelOscillation
open GasketDilationSpace GasketNormalizedMeasure GasketHeatEvaluation GasketHeatKernel
open GasketHeatLocalLower GasketDimensions GasketIntrinsicMetric GasketLocalResistance
open GasketRegularDirichletForm

local notation "μ" => normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "E" => ClosedFormAssociation.energy j

variable (S : Semigroup)

theorem row_oscillation (t : ℝ) (ht : 0 < t) (x y z : Space) :
    |kernel S t x y-kernel S t x z| ≤ coefficient (distance y z) *
      Real.sqrt (kernel S t x x / t) := by
  let s := (t/2).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (half_pos ht)
  have hs2 : 2*(s:ℝ) = t := by rw [Real.coe_toNNReal _ (half_pos ht).le]; ring
  let f := ClosedFormHeatKernel.row μ evaluation (lift S) s hs x
  let u := lift S s hs f
  have hrow (w : Space) : kernel S t x w = evaluation w u := by
    rw [← hs2,double_time_inner S s hs,real_inner_comm,ClosedFormHeatKernel.inner_row]
  have hspec := (GasketInfiniteEnergyDomain.representative_spec
    (GasketEnergyHilbert.toSubmodule u)).choose_spec
  have h := pair_intrinsic_power (values u) hspec.1 hspec.2.1 y z
  rw [← GasketRegularDirichletForm.diagonal] at h
  rw [hrow y,hrow z]
  apply h.trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (coefficient_nonneg _ ENNReal.toReal_nonneg)
  have hbound := ClosedFormHeatSmoothing.energy_lift_le S.operator S.continuous_orbit
    S.contraction S.symmetric S.add S.zero j GasketEnergyHilbert.inclusion_injective
    S.associated s hs f
  change E u u ≤ ‖f‖^2/(2*(s:ℝ)) at hbound
  change E u u ≤ _
  rwa [← diagonal_row_norm_sq S s hs x,hs2] at hbound

private theorem combine_exponents (t d : ℝ) (ht : 0 < t) (hd : 0 ≤ d) :
    d^(resistanceExponent/2)*Real.sqrt (t^(-hausdorff/walk)/t) =
      t^(-hausdorff/walk)*(d/t^(1/walk))^(resistanceExponent/2) := by
  have hleft : t^(-hausdorff/walk)/t = t^((-hausdorff/walk)-1) := by
    rw [Real.rpow_sub ht,Real.rpow_one]
  rw [Real.sqrt_eq_rpow,hleft,← Real.rpow_mul ht.le]
  rw [Real.div_rpow hd (Real.rpow_nonneg ht.le _),← Real.rpow_mul ht.le]
  rw [show t^(-hausdorff/walk)*
      (d^(resistanceExponent/2)/t^(1/walk*(resistanceExponent/2))) =
    d^(resistanceExponent/2)*
      (t^(-hausdorff/walk)/t^(1/walk*(resistanceExponent/2))) by ring,← Real.rpow_sub ht]
  congr 2
  rw [exponent_eq]
  field_simp [positive_walk.ne']
  ring

/-- A uniform modulus in each coordinate, at the intrinsic walk scale of the time. -/
theorem uniform_row_oscillation :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x y z : Space,
      |kernel S t x y-kernel S t x z| ≤ C*t^(-hausdorff/walk)*
        (distance y z / t^(1/walk))^(resistanceExponent/2) := by
  obtain ⟨c,hc,h⟩ := uniform_upper_bound S
  refine ⟨resistanceConstant*Real.sqrt c,mul_pos resistanceConstant_pos (Real.sqrt_pos.mpr hc),
    fun t ht x y z ↦ ?_⟩
  have hd : 0 ≤ distance y z := ENNReal.toReal_nonneg
  apply (row_oscillation S t ht x y z).trans
  apply le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (h t ht x x) ht.le)) (coefficient_nonneg _ hd))
  rw [show c*t^(-hausdorff/walk)/t = c*(t^(-hausdorff/walk)/t) by ring,
    Real.sqrt_mul hc.le,coefficient]
  apply le_of_eq
  calc
    _ = (resistanceConstant*Real.sqrt c)*
        ((distance y z)^(resistanceExponent/2)*Real.sqrt (t^(-hausdorff/walk)/t)) := by ring
    _ = (resistanceConstant*Real.sqrt c)*t^(-hausdorff/walk)*
        (distance y z/t^(1/walk))^(resistanceExponent/2) := by
      rw [combine_exponents t _ ht hd]
      ring

/-- The same uniform modulus controls simultaneous changes in both spatial coordinates. -/
theorem uniform_oscillation :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x y x' y' : Space,
      |kernel S t x y-kernel S t x' y'| ≤ C*t^(-hausdorff/walk)*
        ((distance x x' / t^(1/walk))^(resistanceExponent/2) +
          (distance y y' / t^(1/walk))^(resistanceExponent/2)) := by
  obtain ⟨C,hC,h⟩ := uniform_row_oscillation S
  refine ⟨C,hC,fun t ht x y x' y' ↦ ?_⟩
  have h₁ := h t ht x y y'
  have h₂ := h t ht y' x x'
  rw [symmetric_kernel S t y' x,symmetric_kernel S t y' x'] at h₂
  apply (abs_sub_le _ (kernel S t x y') _).trans
  calc
    _ ≤ C*t^(-hausdorff/walk)*(distance y y'/t^(1/walk))^(resistanceExponent/2) +
        C*t^(-hausdorff/walk)*(distance x x'/t^(1/walk))^(resistanceExponent/2) :=
      add_le_add h₁ h₂
    _ = _ := by rw [mul_add]; ring

end BCCK.GasketHeatKernelOscillation
