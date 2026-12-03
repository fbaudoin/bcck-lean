module
public import BCCK.GasketBoundedHeatGenerator
public import BCCK.GasketCellFormLimit
public import BCCK.GasketHeatPointEvaluation

/-! # The original positive-time heat profile has a bounded original generator -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatBoundedGeneratorProfile
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketCanonicalHeat GasketCellFormLimit GasketHeatEvaluation

local notation "μ" => normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "𝓔" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion
local notation "S" => GasketCanonicalSemigroup.semigroup

theorem heat_bounded (t : ℝ) (ht : 0 < t) (f : Space → ℝ) (B : ℝ)
    (hB : ∀ y, |f y| ≤ B) (x : Space) :
    |∫ y, kernel t x y*f y ∂μ| ≤ B := by
  rw [← Real.norm_eq_abs]
  have hI := integrable_row t ht x
  have hM : Integrable (fun y ↦ kernel t x y*B) μ := hI.mul_const B
  calc
    _ ≤ ∫ y, kernel t x y*B ∂μ := by
      apply norm_integral_le_of_norm_le hM
      apply Eventually.of_forall
      intro y
      rw [norm_mul,Real.norm_eq_abs (kernel t x y),abs_of_nonneg (nonnegative_kernel t ht x y),
        Real.norm_eq_abs (f y)]
      exact mul_le_mul_of_nonneg_left (hB y) (nonnegative_kernel t ht x y)
    _ = B := by rw [integral_mul_const,integral_one t ht x,one_mul]

theorem exists_profile :
    ∃ A : ℝ, 0 < A ∧ ∀ t > 0, ∀ (f : Space → ℝ), Measurable f → MemLp f 2 μ →
      ∀ B : ℝ, (∀ y, |f y| ≤ B) →
      ∃ (u : Domain) (g : Lp ℝ 2 μ),
        (∀ x, profile u x = ∫ y, kernel t x y*f y ∂μ) ∧
        (∀ x, |profile u x| ≤ B) ∧
        (∀ᵐ x ∂μ, |g x| ≤ (A/t)*B) ∧
        (∀ v : Domain, 𝓔 u v = -inner ℝ g (j v)) := by
  obtain ⟨A,hA,hBound⟩ := GasketBoundedHeatDerivative.bounded_heat_derivative
  refine ⟨A,hA,fun t ht f hf hf₂ B hB ↦ ?_⟩
  let t' := t.toNNReal
  have ht' : 0 < t' := Real.toNNReal_pos.mpr ht
  have htR : (t' : ℝ) = t := Real.coe_toNNReal t ht.le
  let u := GasketHeatKernel.lift S t' ht' (hf₂.toLp f)
  obtain ⟨g,hg,hgAE⟩ := GasketBoundedHeatGenerator.generator_ae t ht f hf hf₂ B hB
  have hu' : j u = (S).operator t' (hf₂.toLp f) :=
    DFunLike.congr_fun (GasketHeatKernel.comp_lift S t' ht') _
  have hWeak := (ClosedFormResolvent.weak_graph j GasketRegularDirichletForm.dense_inclusion _ _).mp hg
  obtain ⟨v,hv,hEq⟩ := hWeak
  have hvu : v = u := inclusion_injective (hv.trans hu'.symm)
  subst v
  have hProfile (x : Space) : profile u x = ∫ y, kernel t x y*f y ∂μ := by
    have he := GasketHeatPointEvaluation.integral_eq_evaluation S t' ht' x (hf₂.toLp f)
    change profile u x = _
    rw [← show evaluation x u = profile u x from rfl,← he,htR]
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with y hy
    rw [hy]
  refine ⟨u,g,hProfile,fun x ↦ ?_,?_,hEq⟩
  · rw [hProfile]
    exact heat_bounded t ht f B hB x
  · filter_upwards [hgAE] with x hx
    rw [hx,← (GasketBoundedHeatDerivative.hasDerivAt_heat_integral t ht x f hf B hB).2.deriv]
    exact hBound t ht x f hf B hB

end BCCK.GasketHeatBoundedGeneratorProfile
