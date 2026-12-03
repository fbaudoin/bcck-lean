module
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Finite Doob inequalities for real nonnegative submartingales

The mixed estimate is obtained directly from the actual finite maximal inequality,
real-power layer cake, and the terminal-value weighted measure. Hölder yields the
sharp p/(p−1) bound on every finite measure, without probability normalization or
sigma-finiteness of the filtration. This module is a finite foundation for the
source stochastic-integral moment estimate; it does not assert continuous BDG.
-/

@[expose] public section
noncomputable section
open scoped ENNReal
open MeasureTheory Set

namespace BCCK.FiniteDoobLp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The layer-cake part of Doob's estimate, without any finiteness assumptions. -/
theorem mixed_tail_bound (μ ν : Measure Ω) {Y : Ω → ℝ} (hY : Measurable Y)
    (hYn : ∀ ω, 0 ≤ Y ω) {p : ℝ} (hp : 1 < p)
    (hmax : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {ω | t ≤ Y ω} ≤ ν {ω | t ≤ Y ω}) :
    (ENNReal.ofReal (p - 1)) * (∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂μ) ≤
      ENNReal.ofReal p * (∫⁻ ω, ENNReal.ofReal (Y ω ^ (p - 1)) ∂ν) := by
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ hYn)
    hY.aemeasurable (by linarith : 0 < p),
    lintegral_rpow_eq_lintegral_meas_le_mul ν (ae_of_all _ hYn)
    hY.aemeasurable (by linarith : 0 < p - 1)]
  have hi : (∫⁻ t in Ioi (0 : ℝ), μ {ω | t ≤ Y ω} *
      ENNReal.ofReal (t ^ (p - 1))) ≤
      ∫⁻ t in Ioi (0 : ℝ), ν {ω | t ≤ Y ω} *
        ENNReal.ofReal (t ^ (p - 1 - 1)) := by
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hr : t ^ (p - 1) = t * t ^ (p - 1 - 1) := by
      calc
        t ^ (p - 1) = t ^ ((1 : ℝ) + (p - 1 - 1)) := by congr 1; ring
        _ = t ^ (1 : ℝ) * t ^ (p - 1 - 1) := Real.rpow_add ht0 _ _
        _ = t * t ^ (p - 1 - 1) := by rw [Real.rpow_one]
    rw [hr, ENNReal.ofReal_mul ht0.le]
    have h := mul_le_mul_left (hmax t ht0) (ENNReal.ofReal (t ^ (p - 1 - 1)))
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_right hi (ENNReal.ofReal p * ENNReal.ofReal (p - 1))

/-- Mixed estimate with the literal terminal-value density. -/
theorem mixed_weighted_bound (μ : Measure Ω) {Y Z : Ω → ℝ}
    (hY : Measurable Y) (hYn : ∀ ω, 0 ≤ Y ω)
    (hZ : Measurable Z) (hZn : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z μ)
    {p : ℝ} (hp : 1 < p)
    (hmax : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {ω | t ≤ Y ω} ≤
      ENNReal.ofReal (∫ ω in {ω | t ≤ Y ω}, Z ω ∂μ)) :
    ENNReal.ofReal (p - 1) * (∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂μ) ≤
      ENNReal.ofReal p * (∫⁻ ω, ENNReal.ofReal (Z ω * Y ω ^ (p - 1)) ∂μ) := by
  have htail : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {ω | t ≤ Y ω} ≤
      μ.withDensity (fun ω => ENNReal.ofReal (Z ω)) {ω | t ≤ Y ω} := by
    intro t ht
    rw [withDensity_apply _ (measurableSet_le measurable_const hY),
      ← ofReal_integral_eq_lintegral_ofReal hZi.integrableOn (ae_of_all _ hZn)]
    exact hmax t ht
  have h := mixed_tail_bound μ (μ.withDensity (fun ω => ENNReal.ofReal (Z ω)))
    hY hYn hp htail
  rw [lintegral_withDensity_eq_lintegral_mul μ hZ.ennreal_ofReal
    ((hY.pow_const (p - 1)).ennreal_ofReal)] at h
  simpa only [Pi.mul_apply, ENNReal.ofReal_mul (hZn _)] using h

/-- Finite-time mixed Doob inequality on every finite measure. -/
theorem submartingale_mixed [IsFiniteMeasure μ] {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›}
    {f : ℕ → Ω → ℝ} (hf : Submartingale f 𝒢 μ) (hn : 0 ≤ f)
    (n : ℕ) {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (p - 1) * (∫⁻ ω, ENNReal.ofReal
      (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => f k ω)) ^ p) ∂μ) ≤
    ENNReal.ofReal p * (∫⁻ ω, ENNReal.ofReal (f n ω *
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => f k ω)) ^
        (p - 1)) ∂μ) := by
  apply mixed_weighted_bound μ
    (Finset.measurable_range_sup'' fun k _ =>
      (hf.stronglyMeasurable k).measurable.le (𝒢.le k))
    (fun ω => le_trans (hn 0 ω) (Finset.le_sup' (f := fun k => f k ω) (by simp)))
    ((hf.stronglyMeasurable n).measurable.le (𝒢.le n))
    (hn n) (hf.integrable n) hp
  intro t ht
  rw [ENNReal.ofReal_eq_coe_nnreal ht.le]
  exact maximal_ineq hf hn (ε := ⟨t, ht.le⟩) n

theorem memLp_finite_max {f : ℕ → Ω → ℝ} {e : ℝ≥0∞} (n : ℕ)
    (hf : ∀ k ≤ n, MemLp (f k) e μ) :
    MemLp (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => f k ω)) e μ := by
  have h : MemLp ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f) e μ :=
    Finset.sup'_induction Finset.nonempty_range_add_one f
      (p := fun g : Ω → ℝ => MemLp g e μ) (fun _ ha _ hb => ha.sup hb)
      (fun k hk => hf k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  convert h using 1
  funext ω
  simp

theorem memLp_power_conjugate {Y : Ω → ℝ} (hYn : ∀ ω, 0 ≤ Y ω)
    {p : ℝ} (hp : 1 < p) (hY : MemLp Y (ENNReal.ofReal p) μ) :
    MemLp (fun ω => Y ω ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ := by
  have h := hY.norm_rpow_div (ENNReal.ofReal (p - 1))
  have hp1 : 0 < p - 1 := by linarith
  simpa only [ENNReal.toReal_ofReal hp1.le, Real.norm_of_nonneg (hYn _),
    ← ENNReal.ofReal_div_of_pos hp1] using h

theorem mixed_real_holder (μ : Measure Ω) {Y Z : Ω → ℝ}
    (hY : Measurable Y) (hYn : ∀ ω, 0 ≤ Y ω)
    (hZ : Measurable Z) (hZn : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z μ)
    {p : ℝ} (hp : 1 < p) (hYLp : MemLp Y (ENNReal.ofReal p) μ)
    (hZLp : MemLp Z (ENNReal.ofReal p) μ)
    (hmax : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {ω | t ≤ Y ω} ≤
      ENNReal.ofReal (∫ ω in {ω | t ≤ Y ω}, Z ω ∂μ)) :
    (p - 1) * (∫ ω, Y ω ^ p ∂μ) ≤
      p * (∫ ω, Z ω ^ p ∂μ) ^ (1 / p) *
        (∫ ω, Y ω ^ p ∂μ) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hYP := memLp_power_conjugate hYn hp hYLp
  have := hpq.ennrealOfReal
  have hiProd : Integrable (fun ω => Z ω * Y ω ^ (p - 1)) μ :=
    hZLp.integrable_mul hYP
  have hiPow : Integrable (fun ω => Y ω ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hYn _)] using
      hYLp.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr hp0)) ENNReal.ofReal_ne_top
  have hm := mixed_weighted_bound μ hY hYn hZ hZn hZi hp hmax
  rw [← ofReal_integral_eq_lintegral_ofReal hiPow
      (ae_of_all _ (fun ω => Real.rpow_nonneg (hYn ω) p)),
    ← ofReal_integral_eq_lintegral_ofReal hiProd
      (ae_of_all _ (fun ω => mul_nonneg (hZn ω) (Real.rpow_nonneg (hYn ω) _))),
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ p - 1),
    ← ENNReal.ofReal_mul hp0.le] at hm
  have hmReal : (p - 1) * (∫ ω, Y ω ^ p ∂μ) ≤
      p * (∫ ω, Z ω * Y ω ^ (p - 1) ∂μ) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp0.le
      (integral_nonneg fun ω => mul_nonneg (hZn ω) (Real.rpow_nonneg (hYn ω) _)))).mp hm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ hZn) (ae_of_all _ fun ω => Real.rpow_nonneg (hYn ω) (p - 1)) hZLp hYP
  simp_rw [← Real.rpow_mul (hYn _), hpq.sub_one_mul_conj] at hh
  have hinv : 1 / (p / (p - 1)) = (p - 1) / p := by field_simp
  rw [hinv] at hh
  exact hmReal.trans (by nlinarith)

theorem power_cancel {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 1 < p)
    (hm : (p - 1) * A ≤ p * B ^ (1 / p) * A ^ ((p - 1) / p)) :
    A ^ (1 / p) ≤ (p / (p - 1)) * B ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  by_cases hz : A = 0
  · simp only [hz, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    positivity
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
  have hs : 0 < A ^ ((p - 1) / p) := Real.rpow_pos_of_pos hAp _
  have he : A ^ (1 / p) * A ^ ((p - 1) / p) = A := by
    rw [← Real.rpow_add hAp]
    have he : 1 / p + (p - 1) / p = 1 := by field_simp; ring
    rw [he, Real.rpow_one]
  have hc : (p - 1) * A ^ (1 / p) ≤ p * B ^ (1 / p) := by
    by_contra! hc
    have hh := mul_pos (sub_pos.mpr hc) hs
    nth_rw 1 [← he] at hm
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hp1]
  nlinarith

/-- Doob's strong finite maximal estimate, as the p-th root of actual moments. -/
theorem submartingale_root_bound [IsFiniteMeasure μ] {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›}
    {f : ℕ → Ω → ℝ} (hf : Submartingale f 𝒢 μ) (hn : 0 ≤ f)
    (n : ℕ) {p : ℝ} (hp : 1 < p) (hLp : ∀ k ≤ n, MemLp (f k) (ENNReal.ofReal p) μ) :
    (∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => f k ω)) ^ p ∂μ) ^ (1 / p) ≤
    (p / (p - 1)) * (∫ ω, f n ω ^ p ∂μ) ^ (1 / p) := by
  let Y : Ω → ℝ := fun ω => (Finset.range (n + 1)).sup'
    Finset.nonempty_range_add_one (fun k => f k ω)
  have hY : Measurable Y := Finset.measurable_range_sup'' fun k _ =>
    (hf.stronglyMeasurable k).measurable.le (𝒢.le k)
  have hYn : ∀ ω, 0 ≤ Y ω := fun ω =>
    le_trans (hn 0 ω) (Finset.le_sup' (f := fun k => f k ω) (by simp))
  apply power_cancel (integral_nonneg fun ω => Real.rpow_nonneg (hYn ω) p)
    (integral_nonneg fun ω => Real.rpow_nonneg (hn n ω) p) hp
  apply mixed_real_holder μ hY hYn
    ((hf.stronglyMeasurable n).measurable.le (𝒢.le n)) (hn n) (hf.integrable n) hp
    (memLp_finite_max n hLp) (hLp n le_rfl)
  intro t ht
  rw [ENNReal.ofReal_eq_coe_nnreal ht.le]
  exact maximal_ineq hf hn (ε := ⟨t, ht.le⟩) n

/-- Integral-power form, with the sharp finite Doob constant. -/
theorem submartingale_power_bound [IsFiniteMeasure μ] {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›}
    {f : ℕ → Ω → ℝ} (hf : Submartingale f 𝒢 μ) (hn : 0 ≤ f)
    (n : ℕ) {p : ℝ} (hp : 1 < p) (hLp : ∀ k ≤ n, MemLp (f k) (ENNReal.ofReal p) μ) :
    (∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => f k ω)) ^ p ∂μ) ≤
    (p / (p - 1)) ^ p * (∫ ω, f n ω ^ p ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let A := ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun k => f k ω)) ^ p ∂μ
  let B := ∫ ω, f n ω ^ p ∂μ
  have hYn : ∀ ω, 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => f k ω) := fun ω =>
    le_trans (hn 0 ω) (Finset.le_sup' (f := fun k => f k ω) (by simp))
  have hA : 0 ≤ A := integral_nonneg fun ω => Real.rpow_nonneg (hYn ω) p
  have hB : 0 ≤ B := integral_nonneg fun ω => Real.rpow_nonneg (hn n ω) p
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hA (1 / p))
    (submartingale_root_bound hf hn n hp hLp) hp0.le
  rw [Real.mul_rpow (div_nonneg hp0.le hp1.le) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hA, ← Real.rpow_mul hB] at h
  have he : (1 / p) * p = 1 := by field_simp
  simpa only [he, Real.rpow_one] using h

end BCCK.FiniteDoobLp
