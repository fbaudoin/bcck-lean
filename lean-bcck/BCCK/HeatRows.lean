module

public import PAM.L2Pairing
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Actual heat rows as L² vectors

Symmetry and the literal Chapman--Kolmogorov integral imply the heat-row square
identity in BCCK `eq:heatkernel-square-bound`. The row vectors below are genuine
L² classes of heat functions, not spatial point delta vectors.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

noncomputable section

namespace BCCK.HeatRows

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)

include hp hsym hCK

/-- Each positive-time heat row is genuinely square integrable. -/
theorem memLp_row (t : ℝ) (ht : 0 < t) (x : X) : MemLp (p t x) 2 μ := by
  have hm : Measurable (p t x) :=
    hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  convert (hCK t ht t ht x x).1 using 1
  funext z
  rw [hsym t z x, pow_two]

/-- The actual positive-time heat row, realized in original spatial L². -/
def row (t : ℝ) (ht : 0 < t) (x : X) : Lp ℝ 2 μ :=
  (memLp_row μ p hp hsym hCK t ht x).toLp (p t x)

/-- The chosen L² representative is the original heat row almost everywhere. -/
theorem row_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (row μ p hp hsym hCK t ht x : X → ℝ) =ᵐ[μ] p t x :=
  (memLp_row μ p hp hsym hCK t ht x).coeFn_toLp

/-- Pairing two actual rows gives the exact doubled-time heat kernel. -/
theorem inner_rows (t : ℝ) (ht : 0 < t) (x y : X) :
    inner ℝ (row μ p hp hsym hCK t ht x) (row μ p hp hsym hCK t ht y) =
      p (t + t) x y := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ z, p t x z * p t z y ∂μ := by
      apply integral_congr_ae
      filter_upwards [row_ae μ p hp hsym hCK t ht x,
        row_ae μ p hp hsym hCK t ht y] with z hx hy
      rw [hx, hy, hsym t y z]
    _ = _ := (hCK t ht t ht x y).2

/-- The heat-row squared norm is the literal original diagonal kernel value. -/
theorem norm_row_sq (t : ℝ) (ht : 0 < t) (x : X) :
    ‖row μ p hp hsym hCK t ht x‖ ^ 2 = p (t + t) x x := by
  rw [← real_inner_self_eq_norm_sq, inner_rows]

/-- A genuine all-time diagonal heat bound gives the exact positive-time row estimate. -/
theorem norm_row_sq_le (r C : ℝ)
    (hu : ∀ s > 0, ∀ x, p s x x ≤ C * s ^ (-r))
    (t : ℝ) (ht : 0 < t) (x : X) :
    ‖row μ p hp hsym hCK t ht x‖ ^ 2 ≤ (C * 2 ^ (-r)) * t ^ (-r) := by
  rw [norm_row_sq]
  have h := hu (t + t) (add_pos ht ht) x
  rw [show t + t = 2 * t by ring, Real.mul_rpow (by norm_num) ht.le] at h
  simpa only [mul_assoc, two_mul] using h

/-- The actual row distance has the exact continuous-kernel quadratic expression. -/
theorem dist_rows_sq (t : ℝ) (ht : 0 < t) (x y : X) :
    dist (row μ p hp hsym hCK t ht x) (row μ p hp hsym hCK t ht y) ^ 2 =
      p (t + t) x x - 2 * p (t + t) x y + p (t + t) y y := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_row_sq, norm_row_sq, inner_rows]

/-- Joint spatial kernel continuity gives actual L² continuity of its positive-time row map. -/
theorem continuous_row [TopologicalSpace X] (t : ℝ) (ht : 0 < t)
    (hcont : Continuous (fun z : X × X ↦ p (t + t) z.1 z.2)) :
    Continuous (row μ p hp hsym hCK t ht) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  have hsquared : Continuous (fun x : X ↦
      dist (row μ p hp hsym hCK t ht x) (row μ p hp hsym hCK t ht x₀) ^ 2) := by
    simp_rw [dist_rows_sq]
    exact ((hcont.comp (continuous_id.prodMk continuous_id)).sub
      ((hcont.comp (continuous_id.prodMk continuous_const)).const_mul 2)).add continuous_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.comp hsquared).continuousAt (x := x₀)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg,
    dist_self, abs_zero] using h.tendsto

end BCCK.HeatRows
