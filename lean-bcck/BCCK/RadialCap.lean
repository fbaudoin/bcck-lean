module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Radial caps and bounded L2 approximations

The same radial formula works on every real normed space. Its norm is exactly
min(R, ‖x‖), and it is uniformly 2-Lipschitz. Actual L2 convergence is proved by
dominated convergence on arbitrary measures, including original positive-time
product measures. Growing caps preserve any existing L2 approximation, finite
ranges, and real submodules; no stochastic or projection identity is assumed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BCCK.RadialCap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial truncation to the closed ball, with literal value zero at radius zero. -/
noncomputable def cap (R : ℝ≥0) (x : E) : E := ((R : ℝ) / max (R : ℝ) ‖x‖) • x

@[simp] theorem cap_zero (x : E) : cap 0 x = 0 := by simp [cap]
@[simp] theorem cap_at_zero (R : ℝ≥0) : cap R (0 : E) = 0 := by simp [cap]

theorem cap_eq_self (R : ℝ≥0) (x : E) (hx : ‖x‖ ≤ R) : cap R x = x := by
  by_cases hR : R = 0
  · subst R
    have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
    simp [hx0]
  · rw [cap, max_eq_left hx, div_self (NNReal.coe_ne_zero.mpr hR), one_smul]

/-- The radius and original norm bounds hold simultaneously and exactly. -/
theorem norm_cap (R : ℝ≥0) (x : E) : ‖cap R x‖ = min (R : ℝ) ‖x‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [cap_eq_self R x hx, min_eq_right hx]
  · have hx' : (R : ℝ) < ‖x‖ := lt_of_not_ge hx
    have hn : 0 < ‖x‖ := R.coe_nonneg.trans_lt hx'
    rw [cap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg R.coe_nonneg
      (le_max_of_le_right (norm_nonneg x))), max_eq_right hx'.le,
      div_mul_cancel₀ _ hn.ne', min_eq_left hx'.le]

theorem norm_cap_le_radius (R : ℝ≥0) (x : E) : ‖cap R x‖ ≤ R := by
  rw [norm_cap]; exact min_le_left _ _

theorem norm_cap_le (R : ℝ≥0) (x : E) : ‖cap R x‖ ≤ ‖x‖ := by
  rw [norm_cap]; exact min_le_right _ _

theorem eventually_cap_eq (x : E) : ∀ᶠ R : ℝ≥0 in atTop, cap R x = x := by
  filter_upwards [eventually_ge_atTop (Real.toNNReal ‖x‖)] with R hR
  apply cap_eq_self
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hR)

theorem tendsto_cap (x : E) : Tendsto (fun R : ℝ≥0 ↦ cap R x) atTop (𝓝 x) :=
  by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cap_eq x] with R hR
    exact hR.symm

theorem norm_sub_cap_le_of_norm_le (R : ℝ≥0) (hR : 0 < R) (x y : E)
    (hxy : ‖x‖ ≤ ‖y‖) : ‖cap R x - cap R y‖ ≤ 2 * ‖x - y‖ := by
  let a := max (R : ℝ) ‖x‖
  let b := max (R : ℝ) ‖y‖
  have ha : 0 < a := lt_of_lt_of_le (NNReal.coe_pos.mpr hR) (le_max_left _ _)
  have hb : 0 < b := lt_of_lt_of_le (NNReal.coe_pos.mpr hR) (le_max_left _ _)
  have hab : a ≤ b := max_le_max_left _ hxy
  have hab' : (R : ℝ) / b ≤ (R : ℝ) / a :=
    div_le_div_of_nonneg_left R.coe_nonneg ha hab
  have hb0 : 0 ≤ (R : ℝ) / b := div_nonneg R.coe_nonneg hb.le
  have hb1 : (R : ℝ) / b ≤ 1 := (div_le_one hb).mpr (le_max_left _ _)
  have hba : b - a ≤ ‖x - y‖ := by
    have hy : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have h := norm_sub_norm_le y x
      rw [norm_sub_rev] at h
      linarith
    have hb' : b ≤ a + ‖x - y‖ := max_le
      ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (by have hxa : ‖x‖ ≤ a := le_max_right _ _; linarith)
    linarith
  have hcoeff : ((R : ℝ) / a - R / b) * a = (R / b) * (b - a) := by
    field_simp
  have hsmall : ((R : ℝ) / a - R / b) * ‖x‖ ≤ (R / b) * ‖x - y‖ := by
    calc
      _ ≤ ((R : ℝ) / a - R / b) * a :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hab')
      _ = _ := hcoeff
      _ ≤ _ := mul_le_mul_of_nonneg_left hba hb0
  have hdiff : cap R x - cap R y = ((R : ℝ) / b) • (x - y) +
      ((R : ℝ) / a - R / b) • x := by
    simp only [cap, a, b, smul_sub, sub_smul]
    abel
  rw [hdiff]
  have hn := norm_add_le (((R : ℝ) / b) • (x - y)) (((R : ℝ) / a - R / b) • x)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0,
    Real.norm_of_nonneg (sub_nonneg.mpr hab')] at hn
  have hbd : ((R : ℝ) / b) * ‖x - y‖ ≤ ‖x - y‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hb1
  linarith

/-- Uniform Lipschitz control needs no inner product or completeness hypothesis. -/
theorem lipschitz_cap (R : ℝ≥0) : LipschitzWith 2 (cap (E := E) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hR : R = 0
  · simp [hR]
  · rw [dist_eq_norm, dist_eq_norm]
    norm_num only [NNReal.coe_ofNat]
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact norm_sub_cap_le_of_norm_le R (pos_iff_ne_zero.mpr hR) x y hxy
    · simpa only [norm_sub_rev] using
        norm_sub_cap_le_of_norm_le R (pos_iff_ne_zero.mpr hR) y x hyx

theorem continuous_cap (R : ℝ≥0) : Continuous (cap (E := E) R) :=
  (lipschitz_cap R).continuous

theorem stronglyMeasurable_cap {α : Type*} [MeasurableSpace α] (R : ℝ≥0)
    {f : α → E} (hf : StronglyMeasurable f) : StronglyMeasurable (fun a ↦ cap R (f a)) :=
  (continuous_cap R).comp_stronglyMeasurable hf

theorem aestronglyMeasurable_cap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (R : ℝ≥0) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun a ↦ cap R (f a)) μ :=
  (continuous_cap R).comp_aestronglyMeasurable hf

theorem memLp_cap {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (R : ℝ≥0) {f : α → E} (hf : MemLp f p μ) : MemLp (fun a ↦ cap R (f a)) p μ :=
  hf.mono (aestronglyMeasurable_cap R hf.aestronglyMeasurable)
    (ae_of_all _ fun a ↦ norm_cap_le R (f a))

theorem norm_sub_cap_le (R : ℝ≥0) (x : E) : ‖cap R x - x‖ ≤ 2 * ‖x‖ :=
  (norm_sub_le _ _).trans (by linarith [norm_cap_le R x])

/-- Actual L2 truncation convergence on any measure, including positive-time product measures. -/
theorem tendsto_cap_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) {R : ℕ → ℝ≥0} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n ↦ ∫ a, ‖cap (R n) (f a) - f a‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun a ↦ ‖cap (R n) (f a) - f a‖ ^ 2) μ :=
    ((aestronglyMeasurable_cap (R n) hf.aestronglyMeasurable).sub
      hf.aestronglyMeasurable).norm.pow 2
  have hi : Integrable (fun a ↦ 4 * ‖f a‖ ^ 2) μ :=
    (hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul 4
  have hb (n : ℕ) : ∀ᵐ a ∂μ, ‖‖cap (R n) (f a) - f a‖ ^ 2‖ ≤ 4 * ‖f a‖ ^ 2 := by
    filter_upwards with a
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_sub_cap_le (R n) (f a), norm_nonneg (cap (R n) (f a) - f a)]
  have hl : ∀ᵐ a ∂μ, Tendsto (fun n ↦ ‖cap (R n) (f a) - f a‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards with a
    have he : ∀ᶠ n in atTop, cap (R n) (f a) = f a := hR.eventually (eventually_cap_eq (f a))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    simp [hn]
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun a ↦ 4 * ‖f a‖ ^ 2) hm hi hb hl

theorem tendsto_cap_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) {R : ℕ → ℝ≥0} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n ↦ eLpNorm (fun a ↦ cap (R n) (f a) - f a) 2 μ) atTop (𝓝 0) := by
  have he (n : ℕ) : eLpNorm (fun a ↦ cap (R n) (f a) - f a) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ a, ‖cap (R n) (f a) - f a‖ ^ 2 ∂μ)) := by
    change eLpNorm ((fun a ↦ cap (R n) (f a)) - f) 2 μ = _
    rw [((memLp_cap (R n) hf).sub hf).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, Real.sqrt_eq_rpow,
      Pi.sub_apply]
  simp_rw [he]
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_cap_integral_sq hf hR))
  simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using h

theorem tendsto_cap_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) {R : ℕ → ℝ≥0} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n ↦ (memLp_cap (R n) hf).toLp (fun a ↦ cap (R n) (f a)))
      atTop (𝓝 (hf.toLp f)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ memLp_cap (R n) hf) f hf).mpr
    (tendsto_cap_eLpNorm hf hR)

/-- Truncating an actual finite-range approximant retains its finite range. -/
theorem finite_range_cap {α : Type*} {f : α → E} (hf : (Set.range f).Finite)
    (R : ℝ≥0) : (Set.range (fun a ↦ cap R (f a))).Finite := by
  apply (hf.image (cap R)).subset
  rintro y ⟨a, rfl⟩
  exact ⟨f a, ⟨a, rfl⟩, rfl⟩

/-- The genuine radial composition on the original L2 space. -/
noncomputable def onLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (R : ℝ≥0)
    (f : Lp E 2 μ) : Lp E 2 μ := (lipschitz_cap R).compLp (cap_at_zero R) f

theorem onLp_eq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (R : ℝ≥0)
    (f : Lp E 2 μ) : onLp R f = (memLp_cap R (Lp.memLp f)).toLp (fun a ↦ cap R (f a)) := by
  apply Lp.ext
  exact ((lipschitz_cap R).coeFn_compLp (cap_at_zero R) f).trans
    (memLp_cap R (Lp.memLp f)).coeFn_toLp.symm

theorem tendsto_onLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp E 2 μ) {R : ℕ → ℝ≥0} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n ↦ onLp (R n) f) atTop (𝓝 f) := by
  simp_rw [onLp_eq_toLp]
  simpa only [Lp.toLp_coeFn] using tendsto_cap_Lp (Lp.memLp f) hR

/-- Uniform Lipschitz control retains L2 density after growing radial truncations. -/
theorem tendsto_onLp_approximants {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp E 2 μ} {g : ℕ → Lp E 2 μ} (hg : Tendsto g atTop (𝓝 f))
    {R : ℕ → ℝ≥0} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n ↦ onLp (R n) (g n)) atTop (𝓝 f) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ : Tendsto (fun n ↦ ‖g n - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hg
  have h₂ : Tendsto (fun n ↦ ‖onLp (R n) f - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_onLp f hR)
  apply squeeze_zero (fun n ↦ norm_nonneg _)
    (fun n ↦ (norm_sub_le_norm_sub_add_norm_sub _ (onLp (R n) f) _).trans ?_)
    (by simpa using (h₁.const_mul 2).add h₂)
  apply add_le_add_left
  simpa only [onLp, NNReal.coe_ofNat] using
    (lipschitz_cap (R n)).norm_compLp_sub_le (cap_at_zero (R n)) (g n) f

/-- Apply the cap after projection: it retains the actual projected subspace. -/
theorem cap_mem_submodule (S : Submodule ℝ E) (R : ℝ≥0) {x : E} (hx : x ∈ S) :
    cap R x ∈ S := S.smul_mem _ hx

end BCCK.RadialCap
