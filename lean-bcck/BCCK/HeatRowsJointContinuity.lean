module
public import BCCK.HeatRows

/-! # Actual heat rows vary continuously in positive time and space

The mixed-time spatial pairing is derived from the literal heat semigroup law.
Original positive-time kernel continuity then implies joint L² continuity of
its genuine heat rows, without assuming an L²-valued kernel realization.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace BCCK.HeatRowsJointContinuity
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)

/-- Mixed-time pairing of actual L² heat rows is the literal summed-time heat kernel. -/
theorem inner_rows (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) (x y : X) :
    inner ℝ (HeatRows.row μ p hp hsym hCK s hs x)
      (HeatRows.row μ p hp hsym hCK t ht y) = p (s + t) x y := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ z, p s x z * p t z y ∂μ := by
      apply integral_congr_ae
      filter_upwards [HeatRows.row_ae μ p hp hsym hCK s hs x,
        HeatRows.row_ae μ p hp hsym hCK t ht y] with z hx hy
      rw [hx, hy, hsym t y z]
    _ = _ := (hCK s hs t ht x y).2

/-- Exact original squared distance between rows at different positive times and points. -/
theorem dist_rows_sq (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) (x y : X) :
    dist (HeatRows.row μ p hp hsym hCK s hs x)
      (HeatRows.row μ p hp hsym hCK t ht y) ^ 2 =
      p (s + s) x x - 2 * p (s + t) x y + p (t + t) y y := by
  rw [dist_eq_norm, norm_sub_sq_real, HeatRows.norm_row_sq, HeatRows.norm_row_sq,
    inner_rows]

/-- Actual positive-time joint kernel continuity yields joint time-space L² row continuity. -/
theorem continuous_row [TopologicalSpace X]
    (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2)) :
    Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      HeatRows.row μ p hp hsym hCK q.1 q.1.2 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  have hd : Continuous (fun q : {t : ℝ // 0 < t} × X ↦ p (q.1 + q.1) q.2 q.2) :=
    hcont.comp (show Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      ((⟨q.1 + q.1, add_pos q.1.2 q.1.2⟩ : {t : ℝ // 0 < t}), (q.2, q.2))) by fun_prop)
  have hc : Continuous (fun q : {t : ℝ // 0 < t} × X ↦ p (q.1 + q₀.1) q.2 q₀.2) :=
    hcont.comp (show Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      ((⟨q.1 + q₀.1, add_pos q.1.2 q₀.1.2⟩ : {t : ℝ // 0 < t}),
        (q.2, q₀.2))) by fun_prop)
  have hsquared : Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      dist (HeatRows.row μ p hp hsym hCK q.1 q.1.2 q.2)
        (HeatRows.row μ p hp hsym hCK q₀.1 q₀.1.2 q₀.2) ^ 2) := by
    simp_rw [dist_rows_sq]
    exact (hd.sub (hc.const_mul 2)).add continuous_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.comp hsquared).continuousAt (x := q₀)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg,
    dist_self, abs_zero] using h.tendsto

end BCCK.HeatRowsJointContinuity
