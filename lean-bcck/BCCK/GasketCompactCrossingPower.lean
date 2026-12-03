module

public import BCCK.GasketCompactBoundaryDistance
public import BCCK.GasketCanonicalUpper
public import BCCK.GasketTransitionMoments

/-! # Weighted heat crossings of the original compact gasket -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCompactCrossingPower
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketSpatialCovers
open GasketCompactBoundaryDistance GasketIntrinsicMetric GasketTransition

local notation "K" => embeddedCompact
local notation "μ" => normalized

/-- Heat-crossing mass weighted by a power of the inherited metric distance. -/
def crossing (κ : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x in K, ∫⁻ y in Kᶜ, edist x y ^ κ ∂transition t x ∂μ

/-- The union of corner balls records all points that can make a short crossing. -/
def collar (R : ℝ) : Set Space :=
  ⋃ j : Fin 3, Metric.ball (outerCorner j) (3*R)

theorem measurable_collar (R : ℝ) : MeasurableSet (collar R) :=
  MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet

theorem mem_collar_of_crossing (R : ℝ) (hR : 0 < R) (x y : Space)
    (hx : x ∈ K) (hy : y ∉ K) (hxy : dist x y ≤ R) : x ∈ collar R := by
  obtain ⟨j,_,hj⟩ := exterior_separation x y hx hy
  exact mem_iUnion.mpr ⟨j,(hj.trans (mul_le_mul_of_nonneg_left hxy (by norm_num))).trans_lt
    (by linarith)⟩

theorem mass_collar :
    ∃ A : ℝ, 0 < A ∧ ∀ R > 0, μ (collar R) ≤ ENNReal.ofReal (A*R^hausdorff) := by
  obtain ⟨D,hD,hcmp⟩ := GasketMetricComparison.comparable
  obtain ⟨c,C,hc,hC,hvol⟩ := GasketBallVolume.ahlfors
  let A := C*(3*D)^hausdorff
  have hA : 0 < A := mul_pos hC (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨3*A,by positivity,fun R hR ↦ ?_⟩
  have hball (j : Fin 3) : μ (Metric.ball (outerCorner j) (3*R)) ≤
      ENNReal.ofReal (A*R^hausdorff) := by
    have hs : Metric.ball (outerCorner j) (3*R) ⊆
        GasketBallVolume.ball (outerCorner j) (3*D*R) := by
      intro z hz
      change distance z (outerCorner j) < 3*D*R
      have hz' : dist z (outerCorner j) < 3*R := hz
      calc
        _ ≤ D*dist z (outerCorner j) := (hcmp z (outerCorner j)).2
        _ < D*(3*R) := mul_lt_mul_of_pos_left hz' hD
        _ = _ := by ring
    apply (measure_mono hs).trans
    have h := (hvol (outerCorner j) (3*D*R) (by positivity)).2
    rw [Real.mul_rpow (by positivity : 0 ≤ 3*D) hR.le,← mul_assoc] at h
    exact h
  calc
    _ ≤ ∑' j : Fin 3, μ (Metric.ball (outerCorner j) (3*R)) := measure_iUnion_le _
    _ ≤ ∑' _j : Fin 3, ENNReal.ofReal (A*R^hausdorff) := tsum_le_tsum hball
    _ = _ := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
        mul_assoc]
      congr 1
      unfold A
      ring

/-- The near part uses only the collar volume, and the far part uses an arbitrary higher moment. -/
theorem power_bound (κ q : ℝ) (hκ : 0 < κ) (hq : κ < q) :
    ∃ A M : ℝ, 0 < A ∧ 0 ≤ M ∧ ∀ (t : ℝ≥0), 0 < t → ∀ R > 0,
      crossing κ t ≤ ENNReal.ofReal
        (A * R^(κ+hausdorff) + M*(t:ℝ)^(q/walk)*R^(κ-q)) := by
  obtain ⟨C,c,hC,hc,hUpper⟩ := GasketCanonicalUpper.subgaussian_upper
  obtain ⟨A,hA,hcollar⟩ := mass_collar
  have hq0 : 0 < q := hκ.trans hq
  obtain ⟨M,hM⟩ := GasketTransitionMoments.row_moment_of_subgaussian C c hC hc
    (by simpa only [neg_div,GasketHeatPointwiseUpper.travelExponent] using hUpper) q hq0
  refine ⟨A,(M:ℝ),hA,NNReal.coe_nonneg M,?_⟩
  intro t ht R hR
  let U := collar R
  let S := ENNReal.ofReal (R^κ)
  let D := ENNReal.ofReal (R^(κ-q))
  let T := (M : ℝ≥0∞)*(t:ℝ≥0∞)^(q/walk)
  have hU : MeasurableSet U := measurable_collar R
  have hpoint (x : Space) (hx : x ∈ K) :
      (∫⁻ y in Kᶜ, edist x y^κ ∂transition t x) ≤ U.indicator (fun _ ↦ S) x + D*T := by
    have hm : Measurable (fun y : Space ↦ edist x y^q) :=
      (measurable_const.edist measurable_id).pow_const q
    have hi (y : Space) (hy : y ∈ Kᶜ) :
        edist x y^κ ≤ U.indicator (fun _ ↦ S) x + D*(edist x y^q) := by
      by_cases hxy : dist x y ≤ R
      · have hxU : x ∈ U := mem_collar_of_crossing R hR x y hx hy hxy
        rw [indicator_of_mem hxU]
        apply le_trans _ le_self_add
        rw [edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg hκ.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg hxy hκ.le)
      · apply le_trans _ le_add_self
        rw [edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg hκ.le,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq0.le]
        change ENNReal.ofReal (dist x y^κ) ≤ ENNReal.ofReal (R^(κ-q)) *
          ENNReal.ofReal (dist x y^q)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
        apply ENNReal.ofReal_le_ofReal
        have hd : R < dist x y := lt_of_not_ge hxy
        have he : dist x y ^ κ = dist x y^(κ-q) * dist x y^q := by
          rw [← Real.rpow_add (hR.trans hd),sub_add_cancel]
        rw [he]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR hd.le (sub_nonpos.mpr hq.le))
          (Real.rpow_nonneg dist_nonneg _)
    calc
      _ ≤ ∫⁻ y in Kᶜ, U.indicator (fun _ ↦ S) x + D*(edist x y^q) ∂transition t x :=
        setLIntegral_mono' measurable_embedded.compl hi
      _ = (U.indicator (fun _ ↦ S) x)*(transition t x (Kᶜ)) +
            D*(∫⁻ y in Kᶜ, edist x y^q ∂transition t x) := by
        rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
          lintegral_const_mul D hm]
      _ ≤ _ := by
        have hu : transition t x (Kᶜ) ≤ (1:ℝ≥0∞) := by
          have he : transition t x univ = 1 := measure_univ
          rw [← he]
          exact measure_mono (subset_univ _)
        have hf : (∫⁻ y in Kᶜ, edist x y^q ∂transition t x) ≤ T :=
          (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hM t ht x)
        simpa only [mul_one] using add_le_add
          (mul_le_mul' le_rfl hu) (mul_le_mul' le_rfl hf)
  have hMval : T = ENNReal.ofReal ((M:ℝ)*(t:ℝ)^(q/walk)) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg M),ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg (div_nonneg hq0.le positive_walk.le)]
    rw [ENNReal.ofReal_coe_nnreal]
  unfold crossing
  calc
    _ ≤ ∫⁻ x in K, U.indicator (fun _ ↦ S) x + D*T ∂μ := setLIntegral_mono' measurable_embedded hpoint
    _ ≤ S*μ U + D*T := by
      rw [lintegral_add_left (measurable_const.indicator hU),lintegral_const,Measure.restrict_apply_univ,
        compact_mass,mul_one,lintegral_indicator_const hU]
      exact add_le_add (mul_le_mul' le_rfl (Measure.restrict_le_self U)) le_rfl
    _ ≤ S * ENNReal.ofReal (A*R^hausdorff) + D*T := add_le_add
      (mul_le_mul' le_rfl (hcollar R hR)) le_rfl
    _ = _ := by
      rw [hMval]
      dsimp only [S,D]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le κ),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le (κ-q)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [Real.rpow_add hR]
      ring

end BCCK.GasketCompactCrossingPower
