module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Absolutely integrable convolution exchanges

These auxiliary measure-theoretic statements exchange the original source vertex
and the two time variables only under actual Bochner product integrability.
-/

@[expose] public section

open MeasureTheory Set

namespace PAM.ConvolutionFubini

/-- Restricting the upper time variable to the strict triangle gives its interval integral. -/
theorem integral_upper_triangle (T s : ℝ) (hs : s ∈ Icc 0 T) (f : ℝ → ℝ) :
    (∫ r in Ioc (0 : ℝ) T, if s < r then f r else 0) = ∫ r in s..T, f r := by
  have hset : Ioi s ∩ Ioc (0 : ℝ) T = Ioc s T := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨hsr, _, hrT⟩
      exact ⟨hsr, hrT⟩
    · rintro ⟨hsr, hrT⟩
      exact ⟨hsr, lt_of_le_of_lt hs.1 hsr, hrT⟩
  change (∫ r in Ioc (0 : ℝ) T, (Ioi s).indicator f r) = _
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hset, intervalIntegral.integral_of_le hs.2]

/-- Restricting the lower time variable to the strict triangle gives its interval integral. -/
theorem integral_lower_triangle (T r : ℝ) (hr : r ∈ Icc 0 T) (f : ℝ → ℝ) :
    (∫ s in Ioc (0 : ℝ) T, if s < r then f s else 0) = ∫ s in (0 : ℝ)..r, f s := by
  have hset : Iio r ∩ Ioc (0 : ℝ) T = Ioo 0 r := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨hsr, hs, _⟩
      exact ⟨hs, hsr⟩
    · rintro ⟨hs, hsr⟩
      exact ⟨hsr, hs, le_trans hsr.le hr.2⟩
  change (∫ s in Ioc (0 : ℝ) T, (Iio r).indicator f s) = _
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    hset, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hr.1]

section Exchange

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {ν : Measure ℝ}
  [SFinite μ] [SFinite ν]

omit [SFinite μ] in
/-- Integrating the upper time variable preserves integrability in the source and lower time. -/
theorem integrable_source_lower {F : Y → ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : Y × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
      (μ.prod (ν.prod ν))) :
    Integrable (fun p : Y × ℝ ↦ ∫ r, F p.1 p.2 r ∂ν) (μ.prod ν) := by
  exact ((measurePreserving_prodAssoc μ ν ν).integrable_comp_of_integrable hF).integral_prod_left

/-- Integrating the lower time variable preserves integrability in the source and upper time. -/
theorem integrable_source_upper {F : Y → ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : Y × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
      (μ.prod (ν.prod ν))) :
    Integrable (fun p : Y × ℝ ↦ ∫ s, F p.1 s p.2 ∂ν) (μ.prod ν) := by
  have hs := ((MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := ν) (ν := ν))).integrable_comp_of_integrable hF
  have ha := (measurePreserving_prodAssoc μ ν ν).integrable_comp_of_integrable hs
  exact ha.integral_prod_left

/-- Absolute product integrability justifies exchanging the source vertex and two times.
The source measure can in particular be counting measure on the original countable graph. -/
theorem integral_source_time_swap {F : Y → ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : Y × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
      (μ.prod (ν.prod ν))) :
    (∫ y, ∫ s, ∫ r, F y s r ∂ν ∂ν ∂μ) =
      ∫ r, ∫ y, ∫ s, F y s r ∂ν ∂μ ∂ν := by
  calc
    _ = ∫ y, ∫ r, ∫ s, F y s r ∂ν ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.prod_right_ae] with y hy
      exact integral_integral_swap hy
    _ = _ := integral_integral_swap (integrable_source_upper hF)

/-- The exchanged source and lower-time integral is genuinely integrable in upper time. -/
theorem integrable_upper_integral {F : Y → ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : Y × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
      (μ.prod (ν.prod ν))) :
    Integrable (fun r ↦ ∫ y, ∫ s, F y s r ∂ν ∂μ) ν :=
  (integrable_source_upper hF).integral_prod_right

end Exchange

end PAM.ConvolutionFubini
