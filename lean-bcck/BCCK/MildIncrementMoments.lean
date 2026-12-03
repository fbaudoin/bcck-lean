module
public import BCCK.IncrementMomentArithmetic
public import BCCK.HeatInitialIncrements
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Combining the actual deterministic and stochastic mild increments -/
@[expose] public section
open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace BCCK.MildIncrementMoments

/-- A deterministic heat increment and a genuine stochastic increment give the full mild moment. -/
theorem combine {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℝ) (hp : 2 ≤ p) {u v : Ω → ℝ} (hu : AEMeasurable u P)
    (β m x t A K : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (he : ∀ᵐ ω ∂P, u ω = m+β*v ω) (hm : |m| ≤ A*(x+t))
    (hv : Integrable (fun ω ↦ |v ω| ^ p) P)
    (hb : (∫ ω, |v ω| ^ p ∂P) ≤ K*(x^p+t^p)) :
    Integrable (fun ω ↦ |u ω| ^ p) P ∧
      (∫ ω, |u ω| ^ p ∂P) ≤
      (3:ℝ)^(p-1)*(A^p*2^(p-1)+|β|^p*K)*(x^p+t^p) := by
  have hp0 := zero_lt_two.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have he' : ∀ᵐ ω ∂P, u ω = m+β*v ω+0 := by simpa only [add_zero] using he
  have hv' : Integrable (fun ω ↦ |β*v ω| ^ p) P := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg β) (abs_nonneg _)] using hv.const_mul (|β|^p)
  have hs := IncrementMomentArithmetic.sum_le P p hp1 hu he'
    (integrable_const (|m|^p)) hv' (integrable_const (|(0:ℝ)|^p))
  refine ⟨hs.1,hs.2.trans ?_⟩
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,abs_zero,
    Real.zero_rpow hp0.ne',add_zero]
  simp_rw [abs_mul,Real.mul_rpow (abs_nonneg β) (abs_nonneg _),integral_const_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  have h₁ := Real.rpow_le_rpow (abs_nonneg m) hm hp0.le
  rw [Real.mul_rpow hA (add_nonneg hx ht)] at h₁
  have h₂ : (x+t)^p ≤ 2^(p-1)*(x^p+t^p) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨x,hx⟩ : ℝ≥0) (⟨t,ht⟩ : ℝ≥0) hp1
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hA _))
  have h₄ := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (abs_nonneg β) p)
  nlinarith only [h₃,h₄]

end BCCK.MildIncrementMoments
