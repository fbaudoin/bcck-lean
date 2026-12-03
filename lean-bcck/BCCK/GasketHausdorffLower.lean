module
public import BCCK.GasketHausdorffFinite
public import BCCK.GasketCellMassBound

/-! # Positive intrinsic Hausdorff mass from genuine equal-mass gasket cylinders -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section
set_option quotPrecheck false

namespace BCCK.GasketHausdorffLower
open GasketDilationSpace GasketSpatialCovers GasketSetCorollaries GasketIntrinsicBorel

local notation "I" => GasketIntrinsicMetric.metric
local notation "EI" => (@MetricSpace.toEMetricSpace Space I)
local notation "d" => hausdorffExponent
local notation "ed" => ((I).toPseudoMetricSpace.toPseudoEMetricSpace.toEDist)
local notation "D" => (@Metric.ediam Space ed)

private theorem dyadic_index (r : ℝ) (h₀ : 0 < r) (h₁ : r ≤ 1/2) :
    ∃ n : ℕ, (1/2:ℝ)^(n+2) < r ∧ r ≤ (1/2:ℝ)^(n+1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp
    (tendsto_add_atTop_nat 2)
  have hex : ∃ n : ℕ, (1/2:ℝ)^(n+2) < r :=
    (h.eventually (eventually_lt_nhds h₀)).exists
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  generalize hfind : Nat.find hex = n
  cases n with
  | zero => simpa using h₁
  | succ k =>
    have hk : k < Nat.find hex := by rw [hfind]; exact Nat.lt_succ_self k
    have hbelow := Nat.find_min hex hk
    exact le_of_not_gt hbelow

private theorem real_diam_le (s : Set Space) (htop : D s ≠ ∞)
    (x y : Space) (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ (D s).toReal := by
  have h : @edist Space ed x y ≤ D s := by
    unfold Metric.ediam
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))
  have he := ENNReal.toReal_mono htop h
  rw [GasketIntrinsicMetric.metric_edist] at he
  change GasketIntrinsicMetric.distance x y ≤ (D s).toReal at he
  exact (GasketIntrinsicMetric.euclidean_le x y).trans he

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (sample : Ω → Space) (hSample : Measurable sample)
  (trunc : (n : ℕ) → Ω → Words n)
  (hCell : ∀ n ω, sample ω ∈ cell n (trunc n ω))
  (hMass : ∀ (n : ℕ) (w : Words n), P {ω | trunc n ω = w} = (3:ℝ≥0∞)⁻¹^n)

local notation "ν" => P.map sample

include hSample hCell hMass in
/-- The auxiliary digit law has the correct Hausdorff upper mass bound on all small sets. -/
theorem mass_diam (s : Set Space) (hs : D s ≤ ENNReal.ofReal (1/2)) :
    ν s ≤ 441*(D s)^d := by
  have htop : D s ≠ ∞ := (hs.trans_lt ENNReal.ofReal_lt_top).ne
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at hr
  by_cases hzero : D s = 0
  · have hSmall (n : ℕ) : ν s ≤ 49*(3:ℝ≥0∞)⁻¹^n :=
      GasketCellMassBound.measure_le_of_pair_dist P sample hSample trunc hCell hMass n s
        (fun x hx y hy ↦ (real_diam_le s htop x y hx hy).trans (by rw [hzero,ENNReal.toReal_zero]; positivity))
    have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (3:ℝ≥0∞)⁻¹ < 1 by norm_num)
    have h : Tendsto (fun n : ℕ ↦ 49*(3:ℝ≥0∞)⁻¹^n) atTop (𝓝 (49*0)) :=
      ENNReal.Tendsto.const_mul ht (by norm_num)
    rw [mul_zero] at h
    exact (le_of_tendsto_of_tendsto' tendsto_const_nhds h hSmall).trans bot_le
  have hpos := ENNReal.toReal_pos hzero htop
  obtain ⟨n,hn,hrn⟩ := dyadic_index (D s).toReal hpos hr
  have h' : ENNReal.ofReal ((1/2:ℝ)^(n+2)) ≤ D s := by
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal hn.le
  have hpow := ENNReal.rpow_le_rpow h' exponent_pos.le
  rw [GasketHausdorffFinite.half_factor,pow_add] at hpow
  calc
    ν s ≤ 49*(3:ℝ≥0∞)⁻¹^n :=
      GasketCellMassBound.measure_le_of_pair_dist P sample hSample trunc hCell hMass n s
        (fun x hx y hy ↦ (real_diam_le s htop x y hx hy).trans hrn)
    _ = 441*((3:ℝ≥0∞)⁻¹^n*(3:ℝ≥0∞)⁻¹^2) := by
      have h441 : (441:ℝ≥0∞) = 49*3^2 := by norm_num
      have h49 : (441:ℝ≥0∞)*(3:ℝ≥0∞)⁻¹^2 = 49 := by
        rw [h441,mul_assoc,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,mul_one]
      rw [mul_comm ((3:ℝ≥0∞)⁻¹^n),← mul_assoc,h49]
    _ ≤ _ := mul_le_mul' le_rfl hpow

include hSample hCell hMass in
/-- The compact gasket has positive intrinsic Hausdorff mass from the genuine digit law. -/
theorem compact_ne_zero [IsProbabilityMeasure P] :
    intrinsicHausdorff embeddedCompact ≠ 0 := by
  have hK : sample ⁻¹' embeddedCompact = univ := by
    apply eq_univ_of_forall
    intro ω
    exact subset_compact 0 (trunc 0 ω) (hCell 0 ω)
  have hone : ν embeddedCompact = 1 := by
    rw [Measure.map_apply hSample compact_embedded.measurableSet,hK,measure_univ]
  have hDom : ((441:ℝ≥0∞)⁻¹ • ν) ≤ intrinsicHausdorff := by
    apply @Measure.le_hausdorffMeasure Space EI (inferInstance : MeasurableSpace Space)
      compatible d ((441:ℝ≥0∞)⁻¹ • ν) (ENNReal.ofReal (1/2)) (by norm_num)
    intro s hs
    rw [smul_apply,smul_eq_mul]
    have h := mul_le_mul' (show (441:ℝ≥0∞)⁻¹ ≤ (441:ℝ≥0∞)⁻¹ from le_rfl)
      (mass_diam P sample hSample trunc hCell hMass s hs)
    rw [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul] at h
    exact h
  have h := hDom embeddedCompact
  rw [smul_apply,smul_eq_mul,hone,mul_one] at h
  exact ((by norm_num : 0 < (441:ℝ≥0∞)⁻¹).trans_le h).ne'

end BCCK.GasketHausdorffLower
