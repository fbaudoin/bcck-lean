module

public import BCCK.AdaptedScalarTimeIntegral
public import PAM.L2Pairing

/-! # The original finite-time Bochner integral as a bounded L² functional -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace BCCK.FiniteBochnerPrimitiveNorm

variable {A E : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine finite-measure integral has norm at most square-root measure times its L² norm. -/
theorem norm_integral_le (f : Lp E 2 ν) :
    ‖∫ s, f s ∂ν‖ ≤ Real.sqrt (ν.real univ) * ‖f‖ := by
  let u : Lp ℝ 2 ν := (Lp.memLp f).norm.toLp (fun s ↦ ‖f s‖)
  let one : Lp ℝ 2 ν :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν univ) 1
  have hNorm : ‖u‖ = ‖f‖ := by
    rw [show ‖u‖ = _ from Lp.norm_toLp _ (Lp.memLp f).norm, Lp.norm_def,
      eLpNorm_norm _ (Lp.aestronglyMeasurable f)]
  have hOne : ‖one‖ = Real.sqrt (ν.real univ) := by
    rw [show ‖one‖ = _ from norm_indicatorConstLp (by norm_num) (by norm_num),
      Real.sqrt_eq_rpow]
    norm_num
  have H : (∫ s, ‖f s‖ ∂ν) = inner ℝ one u := by
    rw [PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp,
      indicatorConstLp_coeFn_mem (p := (2:ℝ≥0∞)) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top ν univ) (c := (1:ℝ))] with s hs ho
    have ho' : one s = 1 := ho (mem_univ _)
    change ‖f s‖ = one s * u s
    rw [ho', show u s = ‖f s‖ from hs, one_mul]
  calc
    _ ≤ ∫ s, ‖f s‖ ∂ν := MeasureTheory.norm_integral_le_integral_norm _
    _ = inner ℝ one u := H
    _ ≤ ‖one‖ * ‖u‖ := real_inner_le_norm _ _
    _ = _ := by rw [hOne, hNorm]

end BCCK.FiniteBochnerPrimitiveNorm
