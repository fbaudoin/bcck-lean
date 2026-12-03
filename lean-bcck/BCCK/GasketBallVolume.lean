module
public import BCCK.GasketUnitVolume

/-! # All-scale Ahlfors bounds for the actual normalized intrinsic gasket -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketBallVolume
open GasketDilationSpace GasketInfinitePaths GasketSpatialCovers GasketSetCorollaries
  GasketIntrinsicMetric GasketNormalizedMeasure GasketUnitVolume

local notation "d" => hausdorffExponent
local notation "L" => Metric.diam (GasketCompactSet.compact : Set GasketCompactSet.Plane)

/-- Open balls of the actual intrinsic metric. -/
def ball (x : Space) (r : ℝ) : Set Space := {y | distance y x < r}

private theorem lower_cell (A : ℝ≥0∞) (m k : ℕ) (v : Words (m+k))
    (hA : A ≠ 0) (hAt : A ≠ ∞)
    (hv : 1 ≤ A*(3:ℝ≥0∞)^(m+k)*normalized (cell (m+k) v)) :
    (A*(3:ℝ≥0∞)^k)⁻¹ ≤ normalized (dilation (m:ℤ) '' cell (m+k) v) := by
  let D := A*(3:ℝ≥0∞)^k
  have hD : D ≠ 0 := mul_ne_zero hA (pow_ne_zero _ (by norm_num))
  have hDt : D ≠ ∞ := (ENNReal.mul_lt_top hAt.lt_top
    (ENNReal.pow_lt_top (by norm_num))).ne
  rw [image_mass,zpow_natCast,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat]
  change D⁻¹ ≤ _
  have h : 1 ≤ D*((3:ℝ≥0∞)^m*normalized (cell (m+k) v)) := by
    unfold D
    rwa [← mul_assoc _ _ (normalized _),mul_assoc A,← pow_add,add_comm k m]
  have hb := mul_le_mul' (le_rfl : D⁻¹ ≤ D⁻¹) h
  rwa [mul_one,← mul_assoc,ENNReal.inv_mul_cancel hD hDt,one_mul] at hb

private theorem unit_lower : ∃ V : ℝ≥0∞, 0 < V ∧ V < ∞ ∧
    ∀ x : Space, V ≤ normalized (ball x (1/4)) := by
  obtain ⟨C,hC,hb⟩ := GasketCellMassComparison.bounds
  let A := (ENNReal.ofReal C)^d
  have hA : A ≠ 0 := by
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hC) ENNReal.ofReal_ne_top).ne'
  have hAt : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg exponent_pos.le ENNReal.ofReal_ne_top
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul (16*L^2)
  rw [mul_zero] at h
  obtain ⟨k,hk⟩ := (h.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4))).exists
  let V := (A*(3:ℝ≥0∞)^k)⁻¹
  refine ⟨V,ENNReal.inv_pos.mpr (ENNReal.mul_lt_top hAt.lt_top (ENNReal.pow_lt_top (by norm_num))).ne,
    ENNReal.inv_lt_top.mpr (bot_lt_iff_ne_bot.mpr (mul_ne_zero hA (pow_ne_zero _ (by norm_num : (3:ℝ≥0∞) ≠ 0)))),?_⟩
  intro x
  obtain ⟨m,u,he⟩ := exists_cell x
  have hu : inclusion u ∈ embeddedCompact := mem_range_self u
  obtain ⟨v,z,hz⟩ := mem_iUnion.mp ((cover (m+k)) ▸ hu)
  change cellMap (m+k) v z = inclusion u at hz
  have hc : dilation (m:ℤ) '' cell (m+k) v ⊆ ball x (1/4) := by
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    change distance (dilation (m:ℤ) (cellMap (m+k) v y)) x < 1/4
    rw [← he,← hz,distance_dilation,zpow_natCast]
    have hscale : (2:ℝ)^m*(1/2:ℝ)^(m+k) = (1/2:ℝ)^k := by
      rw [pow_add,← mul_assoc,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]
    calc
      _ ≤ (2:ℝ)^m*((16*L^2)*(1/2:ℝ)^(m+k)) :=
        mul_le_mul_of_nonneg_left (intrinsic_cellMap_le (m+k) v y z) (by positivity)
      _ = (16*L^2)*((2:ℝ)^m*(1/2:ℝ)^(m+k)) := by ring
      _ < _ := by rw [hscale]; exact hk
  have hv := (hb (m+k) v).1
  rw [ENNReal.ofReal_mul hC.le,ENNReal.mul_rpow_of_nonneg _ _ exponent_pos.le,
    two_pow_factor] at hv
  exact (lower_cell A m k v hA hAt hv).trans (measure_mono hc)

private theorem unit_upper : ∃ U : ℝ≥0∞, U < ∞ ∧
    ∀ x : Space, normalized (ball x (1/2)) ≤ U := by
  obtain ⟨U,hUt,hU⟩ := upper_unit
  refine ⟨U,hUt,fun x ↦ hU _ ?_⟩
  intro y hy z hz
  change distance y x < 1/2 at hy
  change distance z x < 1/2 at hz
  have h₁ := (euclidean_le y x).trans_lt hy
  have h₂ := (euclidean_le z x).trans_lt hz
  rw [dist_comm z x] at h₂
  exact (dist_triangle y x z).trans (by linarith)

theorem image_ball (n : ℤ) (x : Space) (r : ℝ) :
    dilation n '' ball x r = ball (dilation n x) ((2:ℝ)^n*r) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change distance (dilation n z) (dilation n x) < _
    rw [distance_dilation]
    exact mul_lt_mul_of_pos_left hz (zpow_pos (by norm_num) _)
  · intro hy
    let z := (dilation n).symm y
    have hz : dilation n z = y := (dilation n).apply_symm_apply y
    refine ⟨z,?_ ,hz⟩
    change distance y (dilation n x) < _ at hy
    rw [← hz,distance_dilation] at hy
    exact (mul_lt_mul_iff_right₀ (zpow_pos (by norm_num : (0:ℝ)<2) n)).mp hy

theorem mass_dilation (n : ℤ) (x : Space) (r : ℝ) :
    normalized (ball (dilation n x) ((2:ℝ)^n*r)) =
      (ENNReal.ofReal ((2:ℝ)^n))^d * normalized (ball x r) := by
  rw [← image_ball,image_mass,factor]

/-- All positive intrinsic balls have the original Hausdorff volume exponent. -/
theorem ahlfors : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Space, ∀ r > 0,
    ENNReal.ofReal (c*r^d) ≤ normalized (ball x r) ∧
      normalized (ball x r) ≤ ENNReal.ofReal (C*r^d) := by
  obtain ⟨V,hV,hVt,hVb⟩ := unit_lower
  obtain ⟨U,hUt,hUb⟩ := unit_upper
  let c := V.toReal
  let C := (U.toReal+1)*(4:ℝ)^d
  have hc : 0 < c := ENNReal.toReal_pos hV.ne' hVt.ne
  have hC : 0 < C := mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c,C,hc,hC,?_⟩
  intro x r hr
  obtain ⟨n,hn⟩ := exists_mem_Ioc_zpow (x := 4*r) (y := (2:ℝ))
    (by positivity) (by norm_num)
  let a := (2:ℝ)^n
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hn₁ : a < 4*r := hn.1
  have hn₂ : 4*r ≤ a*2 := by
    have h := hn.2
    rwa [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at h
  have hrlo : 1/4 ≤ r/a := (le_div_iff₀ ha).mpr (by linarith)
  have hrup : r/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
  let y := (dilation n).symm x
  have hy : dilation n y = x := (dilation n).apply_symm_apply x
  have H := mass_dilation n y (r/a)
  change normalized (ball (dilation n y) (a*(r/a))) =
    (ENNReal.ofReal a)^d * normalized (ball y (r/a)) at H
  rw [hy,mul_div_cancel₀ _ ha.ne'] at H
  have hl : V ≤ normalized (ball y (r/a)) :=
    (hVb y).trans (measure_mono (fun _ ht ↦ lt_of_lt_of_le ht hrlo))
  have hu : normalized (ball y (r/a)) ≤ U :=
    (measure_mono (fun _ ht ↦ lt_of_lt_of_le ht hrup)).trans (hUb y)
  constructor
  · rw [H,ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_rpow_of_nonneg hr.le exponent_pos.le]
    change ENNReal.ofReal V.toReal * (ENNReal.ofReal r)^d ≤ _
    rw [ENNReal.ofReal_toReal hVt.ne,mul_comm V]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith))
      exponent_pos.le) hl
  · have hU : U ≤ ENNReal.ofReal (U.toReal+1) := by
      calc
        U = ENNReal.ofReal U.toReal := (ENNReal.ofReal_toReal hUt.ne).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    calc
      _ = (ENNReal.ofReal a)^d * normalized (ball y (r/a)) := H
      _ ≤ (ENNReal.ofReal (4*r))^d * ENNReal.ofReal (U.toReal+1) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hn₁.le) exponent_pos.le)
          (hu.trans hU)
      _ = ENNReal.ofReal (C*r^d) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 4*r) exponent_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le]
        congr 1
        dsimp only [C]
        ring

end BCCK.GasketBallVolume
