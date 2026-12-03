module

public import BCCK.ResolventSpectralMeasure
public import BCCK.HeatComplexEvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Absence of zero resolvent spectral mass for the actual original heat operator

Continuous bounded cutoffs concentrate at zero. Their CFC images vanish on the
actual dense resolvent range, then on all original vectors by contraction.
Exact spectral norm moments and finite dominated convergence exclude the atom.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ResolventZeroAtom
open HeatResolventRangeCalculus

/-- Genuine bounded continuous cutoff concentrating at zero resolvent frequency. -/
def cutoff (n : ℕ) : C(Coordinate, ℝ) where
  toFun ρ := (1 + ((n : ℝ) + 1) * (ρ : ℝ))⁻¹
  continuous_toFun := (continuous_const.add (continuous_const.mul continuous_subtype_val)).inv₀
    (fun ρ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (mul_nonneg (by positivity) ρ.property.1))))

/-- Every actual scalar cutoff lies between zero and one. -/
theorem cutoff_bounds (n : ℕ) (ρ : Coordinate) : 0 ≤ cutoff n ρ ∧ cutoff n ρ ≤ 1 := by
  have hd : 1 ≤ 1 + ((n : ℝ) + 1) * (ρ : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) ρ.property.1)
  change 0 ≤ (1 + ((n : ℝ) + 1) * (ρ : ℝ))⁻¹ ∧ _
  exact ⟨inv_nonneg.mpr (zero_le_one.trans hd), inv_le_one_of_one_le₀ hd⟩

/-- Multiplication by the original coordinate gives a uniform vanishing bound. -/
theorem cutoff_coordinate_bound (n : ℕ) (ρ : Coordinate) :
    ‖cutoff n ρ * (ρ : ℝ)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hd : 0 < 1 + ((n : ℝ) + 1) * (ρ : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hn.le ρ.property.1))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cutoff_bounds n ρ).1 ρ.property.1)]
  change (1 + ((n : ℝ) + 1) * (ρ : ℝ))⁻¹ * (ρ : ℝ) ≤ ((n : ℝ) + 1)⁻¹
  rw [mul_comm, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hd hn]
  nlinarith

/-- Scalar cutoffs are contractions in the actual original continuous-map norm. -/
theorem norm_cutoff_le (n : ℕ) : ‖cutoff n‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro ρ
  rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_bounds n ρ).1]
  exact (cutoff_bounds n ρ).2

/-- Uniform original-coordinate weighted norm bound. -/
theorem norm_cutoff_coordinate_le (n : ℕ) :
    ‖cutoff n * coordinate‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro ρ
  exact cutoff_coordinate_bound n ρ

/-- The scalar cutoff scale genuinely converges to zero. -/
theorem inverse_index_tendsto_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).atTop_add
      tendsto_const_nhds)

/-- Pointwise scalar concentration is exactly the indicator of the zero coordinate. -/
theorem cutoff_tendsto (ρ : Coordinate) :
    Tendsto (fun n ↦ cutoff n ρ) atTop (𝓝 ({ρ : Coordinate | (ρ : ℝ) = 0}.indicator
      (fun _ ↦ (1 : ℝ)) ρ)) := by
  by_cases hz : (ρ : ℝ) = 0
  · simp only [indicator_of_mem (show ρ ∈ {ρ : Coordinate | (ρ : ℝ) = 0} from hz)]
    simpa only [cutoff, ContinuousMap.coe_mk, hz, mul_zero, add_zero, inv_one] using
      (tendsto_const_nhds (x := (1 : ℝ)))
  · have hp : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.property.1 (Ne.symm hz)
    have hN := (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).add_atTop (hN.atTop_mul_const hp)
    simp only [indicator_of_notMem (show ρ ∉ {ρ : Coordinate | (ρ : ℝ) = 0} from hz)]
    convert (tendsto_inv_atTop_zero.comp hd) using 1
    funext n
    rfl

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
local notation "H" => Lp ℂ 2 μ
local notation "R" => HeatResolventComplexification.operator μ p hp hn hmass hsym r C hu hc
local notation "L" => calculus μ p hp hn hmass hsym r C hu hc hCK

/-- The actual cutoff functions of the original bounded resolvent. -/
def operator (n : ℕ) : H →L[ℂ] H := L (cutoff n)

/-- Each actual cutoff operator contracts every original complex L² vector. -/
theorem norm_operator_apply_le (n : ℕ) (u : H) :
    ‖operator μ p hp hn hmass hsym r C hu hc hCK n u‖ ≤ ‖u‖ := by
  have hb : ‖operator μ p hp hn hmass hsym r C hu hc hCK n‖ ≤ 1 :=
    (norm_calculus_le μ p hp hn hmass hsym r C hu hc hCK _).trans (norm_cutoff_le n)
  exact (operator μ p hp hn hmass hsym r C hu hc hCK n).le_opNorm u |>.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg u))

/-- The actual cutoff operator decays uniformly on every original resolvent image. -/
theorem norm_operator_resolvent_le (n : ℕ) (u : H) :
    ‖operator μ p hp hn hmass hsym r C hu hc hCK n (R u)‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖u‖ := by
  have he : operator μ p hp hn hmass hsym r C hu hc hCK n (R u) = L (cutoff n * coordinate) u := by
    have hm := map_mul (calculusHom μ p hp hn hmass hsym r C hu hc hCK) (cutoff n) coordinate
    rw [← calculus_coordinate μ p hp hn hmass hsym r C hu hc hCK]
    exact congrArg (fun T : H →L[ℂ] H ↦ T u) hm.symm
  rw [he]
  exact (L (cutoff n * coordinate)).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_right
      ((norm_calculus_le μ p hp hn hmass hsym r C hu hc hCK _).trans
        (norm_cutoff_coordinate_le n)) (norm_nonneg u))

/-- Actual dense range and contraction extend cutoff decay to every original vector. -/
theorem operator_tendsto_zero (u : H) :
    Tendsto (fun n ↦ operator μ p hp hn hmass hsym r C hu hc hCK n u) atTop (𝓝 0) := by
  have hrange (v : H) : Tendsto
      (fun n ↦ operator μ p hp hn hmass hsym r C hu hc hCK n (R v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
      norm_operator_resolvent_le μ p hp hn hmass hsym r C hu hc hCK n v)
    simpa only [zero_mul] using inverse_index_tendsto_zero.mul_const ‖v‖
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, ⟨w, rfl⟩, huv⟩ := Metric.mem_closure_iff.mp
    (HeatComplexEvolution.denseRange_resolvent μ p hp hn hmass hsym r C hu hc hCK u)
    (ε / 2) (half_pos hε)
  have ht := Metric.tendsto_nhds.mp (hrange w) (ε / 2) (half_pos hε)
  filter_upwards [ht] with n hn'
  rw [dist_zero_right]
  have hs : operator μ p hp hn hmass hsym r C hu hc hCK n u =
      operator μ p hp hn hmass hsym r C hu hc hCK n (u - R w) +
        operator μ p hp hn hmass hsym r C hu hc hCK n (R w) := by rw [map_sub]; abel
  rw [hs]
  have he : ‖u - R w‖ < ε / 2 := by simpa only [dist_eq_norm] using huv
  have hv : ‖operator μ p hp hn hmass hsym r C hu hc hCK n (R w)‖ < ε / 2 := by
    simpa only [dist_zero_right] using hn'
  have hb := norm_operator_apply_le μ p hp hn hmass hsym r C hu hc hCK n (u - R w)
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The actual scalar resolvent measure has no mass at zero on its proved coordinate interval. -/
theorem measure_zero (u : H) :
    ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK u
      {ρ | (ρ : ℝ) = 0} = 0 := by
  let ν := ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK u
  let Z : Set Coordinate := {ρ | (ρ : ℝ) = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun continuous_subtype_val.measurable
    measurable_const
  have hlim : ∀ ρ : Coordinate, Tendsto (fun n ↦ (cutoff n ρ) ^ 2) atTop
      (𝓝 (Z.indicator (fun _ ↦ (1 : ℝ)) ρ)) := by
    intro ρ
    have h := (cutoff_tendsto ρ).pow 2
    by_cases hz : ρ ∈ Z
    · simpa only [show {ρ : Coordinate | (ρ : ℝ) = 0} = Z from rfl,
        indicator_of_mem hz, one_pow] using h
    · simpa only [show {ρ : Coordinate | (ρ : ℝ) = 0} = Z from rfl,
        indicator_of_notMem hz, zero_pow (by decide : 2 ≠ 0)] using h
  have hD := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((cutoff n).continuous.pow 2).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ Filter.Eventually.of_forall (fun ρ ↦ show ‖(cutoff n ρ) ^ 2‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [(cutoff_bounds n ρ).1, (cutoff_bounds n ρ).2]))
    (Filter.Eventually.of_forall hlim)
  have hzero : Tendsto (fun n ↦ ∫ ρ, (cutoff n ρ) ^ 2 ∂ν) atTop (𝓝 0) := by
    have hm := ((operator_tendsto_zero μ p hp hn hmass hsym r C hu hc hCK u).norm).pow 2
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)] at hm
    convert hm using 1
    funext n
    exact (ResolventSpectralMeasure.norm_calculus_apply_sq
      μ p hp hn hmass hsym r C hu hc hCK u (cutoff n)).symm
  have hi : (∫ ρ, Z.indicator (fun _ ↦ (1 : ℝ)) ρ ∂ν) = 0 :=
    tendsto_nhds_unique hD hzero
  change (∫ ρ, Z.indicator (1 : Coordinate → ℝ) ρ ∂ν) = 0 at hi
  rw [integral_indicator_one hZ] at hi
  exact (ENNReal.toReal_eq_zero_iff (ν Z)).mp hi |>.resolve_right (measure_ne_top ν Z)

include hCK in
/-- The literal real-line scalar measure of the actual original resolvent has no zero atom. -/
theorem real_measure_zero (u : H) :
    HeatResolventComplexification.spectralMeasure μ p hp hn hmass hsym r C hu hc u {0} = 0 := by
  rw [ResolventSpectralMeasure.real_measure_singleton μ p hp hn hmass hsym r C hu hc hCK]
  exact measure_zero μ p hp hn hmass hsym r C hu hc hCK u

end BCCK.ResolventZeroAtom
