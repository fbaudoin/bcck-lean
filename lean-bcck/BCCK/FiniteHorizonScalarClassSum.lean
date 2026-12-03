module

public import BCCK.FiniteHorizonScalarProcessL2

/-! # Actual finite-horizon scalar representatives add under the common cutoff -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.FiniteHorizonScalarClassSum

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Cl" => FiniteHorizonScalarProcessL2.clip

theorem three (T : ℝ≥0) (a b c : Lp ℝ 2 ν) (u v w : ℝ≥0 → Ω → ℝ)
    (ha : a =ᵐ[ν] Cl T u) (hb : b =ᵐ[ν] Cl T v) (hc : c =ᵐ[ν] Cl T w) :
    (a+b+c : Lp ℝ 2 ν) =ᵐ[ν] Cl T (fun t ω ↦ u t ω + v t ω + w t ω) := by
  refine (Lp.coeFn_add (a+b) c).trans ?_
  filter_upwards [Lp.coeFn_add a b, ha, hb, hc] with q h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, h₁, h₂, h₃, h₄, FiniteHorizonScalarProcessL2.clip]
  by_cases hq : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hq]; rfl
  · simp [indicator_of_notMem hq]

theorem linear_sum {I : Type*} [Fintype I] (T : ℝ≥0) (c : I → ℝ)
    (F : I → Lp ℝ 2 ν) (u : I → ℝ≥0 → Ω → ℝ)
    (hu : ∀ i, F i =ᵐ[ν] Cl T (u i)) :
    (∑ i, c i • F i : Lp ℝ 2 ν) =ᵐ[ν] Cl T (fun t ω ↦ ∑ i, c i * u i t ω) := by
  classical
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ c i • F i)).trans ?_
  have hc := ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (c i) (F i))
  filter_upwards [hc, ae_all_iff.mpr hu] with q h₁ h₂
  simp only [FiniteHorizonScalarProcessL2.clip]
  by_cases hq : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hq]
    exact Finset.sum_congr rfl (fun i _ ↦ by
      rw [h₁ i, Pi.smul_apply, h₂ i, FiniteHorizonScalarProcessL2.clip, indicator_of_mem hq,
        smul_eq_mul]; rfl)
  · simp only [indicator_of_notMem hq]
    apply Finset.sum_eq_zero
    intro i _
    rw [h₁ i, Pi.smul_apply, h₂ i, FiniteHorizonScalarProcessL2.clip, indicator_of_notMem hq,
      smul_zero]

end BCCK.FiniteHorizonScalarClassSum
