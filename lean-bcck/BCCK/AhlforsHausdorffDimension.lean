module
public import BCCK.AhlforsCoveringExponent
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Hausdorff dimension equals the exponent of the original Ahlfors measure -/

@[expose] public section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1300000

namespace BCCK.AhlforsHausdorffDimension

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (d : ℝ≥0) (hd : 0 < d) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ x : X, ∀ r > 0, ENNReal.ofReal (c*r^(d:ℝ)) ≤ μ (ball x r))
  (hu : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^(d:ℝ)))

local notation "D" => (d:ℝ)

include hd hC hu in
omit [BorelSpace X] in
/-- A nonempty small set has measure at most a fixed multiple of its diameter to the source power. -/
theorem measure_le_diameter (s : Set X) (hs : ediam s ≤ 1) :
    μ s ≤ (ENNReal.ofReal C*(2:ℝ≥0∞)^D)*(ediam s)^D := by
  by_cases hn : s.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hfin : ediam s ≠ ∞ := (hs.trans_lt (by norm_num)).ne
    by_cases hz : ediam s = 0
    · have he : s ⊆ {x} := by
        intro y hy
        rw [mem_singleton_iff]
        exact edist_eq_zero.mp (le_antisymm (hz ▸ edist_le_ediam_of_mem hy hx) bot_le)
      have hnull := AhlforsMeasure.measure_singleton_eq_zero D C (show (0:ℝ) < D from hd) hu x
      exact (measure_mono he).trans (hnull ▸ bot_le)
    · let δ := (ediam s).toReal
      have hδ : 0 < δ := ENNReal.toReal_pos hz hfin
      have hsub : s ⊆ ball x (2*δ) := by
        intro y hy
        have h := ENNReal.toReal_mono hfin (edist_le_ediam_of_mem hy hx)
        rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at h
        exact h.trans_lt (by linarith)
      refine (measure_mono hsub).trans ((hu x _ (by positivity)).trans_eq ?_)
      have hpow : ENNReal.ofReal ((2*δ)^D) = (2:ℝ≥0∞)^D*(ediam s)^D := by
        rw [← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2*δ), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ENNReal.ofReal_toReal hfin, ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg]
        norm_num
      rw [ENNReal.ofReal_mul hC.le,hpow,mul_assoc]
  · rw [not_nonempty_iff_eq_empty.mp hn,measure_empty]
    exact bot_le

include hc hC hl hu in
/-- The critical Hausdorff measure is finite on each closed ball by actual finite Ahlfors covers. -/
theorem closedBall_measure_lt_top (x : X) (R : ℝ) (hR : 0 ≤ R) : μH[D] (closedBall x R) < ⊤ := by
  let ε (n : ℕ) : ℝ≥0 := (1/2)^n
  let K : ℝ := C*(R+1)^D*2^D/c
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hε (n : ℕ) : 0 < ε n := pow_pos (by norm_num) _
  have hnet (n : ℕ) := AhlforsCoveringExponent.exists_net μ D c C hc hl hu x R hR
    (ε n) (hε n) (pow_le_one₀ (by norm_num) (by norm_num))
  choose F _ hcover hcard using hnet
  let r := fun n ↦ (2:ℝ≥0∞)*(ε n : ℝ≥0∞)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (1/2:ℝ≥0∞)^n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hh : Tendsto (fun n : ℕ ↦ (2:ℝ≥0∞)*(1/2:ℝ≥0∞)^n) atTop (𝓝 (2*0)) :=
      ENNReal.Tendsto.const_mul h (by norm_num)
    simpa only [r,ε,ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (2:ℝ≥0) ≠ 0),ENNReal.coe_one,
      ENNReal.coe_ofNat,mul_zero] using hh
  let S (n : ℕ) (i : F n) := { y : X | edist y i ≤ (ε n : ℝ≥0∞) }
  have hdiam (n : ℕ) (i : F n) : ediam (S n i) ≤ r n := by
    apply ediam_le
    intro y hy z hz
    change edist z (i:X) ≤ (ε n : ℝ≥0∞) at hz
    rw [edist_comm z (i:X)] at hz
    exact (edist_triangle y (i:X) z).trans (by dsimp only [r]; rw [two_mul]; exact add_le_add hy hz)
  have hsub (n : ℕ) : closedBall x R ⊆ ⋃ i, S n i := by
    intro y hy
    obtain ⟨z,hz,hed⟩ := hcover n hy
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hed⟩
  have hbound := Measure.hausdorffMeasure_le_liminf_sum D (closedBall x R) r hr S
    (Eventually.of_forall hdiam) (Eventually.of_forall hsub)
  have hKfin : ENNReal.ofReal K*(2:ℝ≥0∞)^D < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg d.coe_nonneg (by norm_num))
  refine (hbound.trans ?_).trans_lt hKfin
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  have hε0 : (0:ℝ) < (ε n:ℝ) := hε n
  have hsize : ((F n).card : ℝ≥0∞) ≤ ENNReal.ofReal K*(ε n:ℝ≥0∞)^(-D) := by
    have hh := ENNReal.ofReal_le_ofReal (hcard n)
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hK, ← ENNReal.ofReal_rpow_of_pos hε0,
      ENNReal.ofReal_coe_nnreal] at hh
    exact hh
  have hpow0 : (ε n:ℝ≥0∞)^D ≠ 0 := (ENNReal.rpow_pos (ENNReal.coe_pos.mpr (hε n)) ENNReal.coe_ne_top).ne'
  have hpowtop : (ε n:ℝ≥0∞)^D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg ENNReal.coe_ne_top
  calc
    _ ≤ ∑ _i : F n, (r n)^D := Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (hdiam n i) d.coe_nonneg)
    _ = ((F n).card : ℝ≥0∞)*(r n)^D := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ (ENNReal.ofReal K*(ε n:ℝ≥0∞)^(-D))*(r n)^D := mul_le_mul' hsize le_rfl
    _ = ENNReal.ofReal K*(2:ℝ≥0∞)^D := by
      dsimp only [r]
      rw [ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg, ENNReal.rpow_neg]
      calc
        _ = ENNReal.ofReal K*(2:ℝ≥0∞)^D*(((ε n:ℝ≥0∞)^D)⁻¹*(ε n:ℝ≥0∞)^D) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hpow0 hpowtop,mul_one]

include hd hc hC hl hu in
/-- On a nonempty source space, the actual Hausdorff dimension is exactly the Ahlfors exponent. -/
theorem dimH_univ (o : X) : dimH (univ : Set X) = (d : ℝ≥0∞) := by
  apply le_antisymm
  · rw [← Metric.iUnion_ball_nat_succ o, dimH_iUnion]
    exact iSup_le (fun n ↦ dimH_le_of_hausdorffMeasure_ne_top
      ((measure_mono ball_subset_closedBall).trans_lt
        (closedBall_measure_lt_top μ d c C hc hC hl hu o _ (by positivity))).ne)
  · let b := ENNReal.ofReal C*(2:ℝ≥0∞)^D
    have hb : 0 < b := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
    have hbtop : b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg (by norm_num))
    have hH : b⁻¹ • μ ≤ μH[D] := by
      apply Measure.le_hausdorffMeasure D _ 1 (by norm_num)
      intro s hs
      rw [smul_apply, smul_eq_mul]
      have hh := mul_le_mul' (show b⁻¹ ≤ b⁻¹ from le_rfl) (measure_le_diameter μ d hd C hC hu s hs)
      rw [← mul_assoc,ENNReal.inv_mul_cancel hb.ne' hbtop,one_mul] at hh
      exact hh
    have hμ : 0 < μ (univ : Set X) := by
      have h := hl o 1 one_pos
      rw [Real.one_rpow,mul_one] at h
      exact (ENNReal.ofReal_pos.mpr hc).trans_le (h.trans (measure_mono (subset_univ _)))
    apply le_dimH_of_hausdorffMeasure_ne_zero
    have hh := hH (univ : Set X)
    rw [smul_apply,smul_eq_mul] at hh
    exact ((ENNReal.mul_pos (ENNReal.inv_pos.mpr hbtop).ne' hμ.ne').trans_le hh).ne'

end BCCK.AhlforsHausdorffDimension
