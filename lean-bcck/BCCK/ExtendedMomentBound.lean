module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # An actual bracket moment inequality in the extended expectation convention -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace BCCK.ExtendedMomentBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A genuine finite bracket estimate determines its unrestricted nonnegative-expectation version. -/
theorem lintegral_le_of_integrable_bound (A B : Ω → ℝ) (hB : AEMeasurable B P)
    (hAn : 0 ≤ᵐ[P] A) (hBn : 0 ≤ᵐ[P] B) (C : ℝ) (hC : 0 < C)
    (hf : Integrable B P → Integrable A P ∧ (∫ ω, A ω ∂P) ≤ C * ∫ ω, B ω ∂P) :
    (∫⁻ ω, ENNReal.ofReal (A ω) ∂P) ≤ ENNReal.ofReal C *
      ∫⁻ ω, ENNReal.ofReal (B ω) ∂P := by
  by_cases h : (∫⁻ ω, ENNReal.ofReal (B ω) ∂P) = ⊤
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  · have hb : Integrable B P :=
      ⟨hB.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hBn).mpr (lt_top_iff_ne_top.mpr h)⟩
    obtain ⟨ha,hh⟩ := hf hb
    rw [← ofReal_integral_eq_lintegral_ofReal ha hAn,
      ← ofReal_integral_eq_lintegral_ofReal hb hBn, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hh

end BCCK.ExtendedMomentBound
