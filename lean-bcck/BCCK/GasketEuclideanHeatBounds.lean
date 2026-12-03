module
public import BCCK.GasketCanonicalWalkDimension

/-! # The original gasket estimates in its compatible Euclidean realization -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEuclideanHeatBounds
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric GasketNormalizedMeasure

local notation "p" => GasketCanonicalHeat.kernel

/-- The literal normalized Hausdorff measure has the same volume exponent in
the compatible Euclidean realization used by the stochastic interfaces. -/
theorem ahlfors :
    ∃ v V : ℝ, 0 < v ∧ 0 < V ∧ ∀ x : Space, ∀ R > 0,
      ENNReal.ofReal (v*R^hausdorff) ≤ normalized (Metric.ball x R) ∧
      normalized (Metric.ball x R) ≤ ENNReal.ofReal (V*R^hausdorff) := by
  obtain ⟨D,hD,hd⟩ := GasketMetricComparison.comparable
  obtain ⟨v,V,hv,hV,hA⟩ := GasketBallVolume.ahlfors
  let a := D^hausdorff
  have ha : 0 < a := Real.rpow_pos_of_pos hD _
  refine ⟨v,V*a,hv,mul_pos hV ha,?_⟩
  intro x R hR
  have hlo : GasketBallVolume.ball x R ⊆ Metric.ball x R :=
    fun z hz ↦ (euclidean_le z x).trans_lt hz
  have hhi : Metric.ball x R ⊆ GasketBallVolume.ball x (D*R) := by
    intro z hz
    exact ((hd z x).2).trans_lt (mul_lt_mul_of_pos_left hz hD)
  have hl := ((hA x R hR).1).trans (measure_mono hlo)
  change ENNReal.ofReal (v*R^hausdorff) ≤ _ at hl
  refine ⟨hl,(measure_mono hhi).trans ?_⟩
  have hu := (hA x (D*R) (mul_pos hD hR)).2
  change normalized (GasketBallVolume.ball x (D*R)) ≤
    ENNReal.ofReal (V*(D*R)^hausdorff) at hu
  rw [Real.mul_rpow hD.le hR.le,← mul_assoc] at hu
  exact hu

/-- The original two-sided kernel bounds hold with compatible Euclidean
distance after changing only their positive structural constants. -/
theorem subgaussian :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t > 0, ∀ x y : Space,
      c*t^(-(hausdorff/walk))*Real.exp (-(C*(dist x y^walk/t)^(1/(walk-1)))) ≤ p t x y ∧
      p t x y ≤ C*t^(-(hausdorff/walk))*Real.exp (-(c*(dist x y^walk/t)^(1/(walk-1)))) := by
  obtain ⟨D,hD,hd⟩ := GasketMetricComparison.comparable
  obtain ⟨_,_,c,C,hc,hC,h⟩ := GasketCanonicalWalkDimension.walk_dimension
  let e : ℝ := 1/(walk-1)
  let K := (D^walk)^e
  let C' := max C (C*K)
  have he : 0 ≤ e := one_div_nonneg.mpr (sub_nonneg.mpr (one_le_two.trans two_le_walk))
  refine ⟨c,C',hc,hC.trans_le (le_max_left _ _),?_⟩
  intro t ht x y
  let E := (dist x y^walk/t)^e
  let I := (distance x y^walk/t)^e
  have hE : 0 ≤ E := Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _
  have hF : 0 ≤ t^(-(hausdorff/walk)) := Real.rpow_nonneg ht.le _
  have hA : E ≤ I := Real.rpow_le_rpow
    (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le)
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow dist_nonneg (hd x y).1 positive_walk.le) ht.le) he
  have hB : I ≤ K*E := by
    calc
      _ ≤ ((D*dist x y)^walk/t)^e := Real.rpow_le_rpow
        (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ht.le)
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow ENNReal.toReal_nonneg (hd x y).2 positive_walk.le) ht.le) he
      _ = _ := by
        rw [Real.mul_rpow hD.le dist_nonneg, mul_div_assoc,
          Real.mul_rpow (Real.rpow_nonneg hD.le _)
            (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le)]
  have hu1 : -(c*I) ≤ -(c*E) := neg_le_neg (mul_le_mul_of_nonneg_left hA hc.le)
  have hl1 : C*I ≤ C'*E := by
    calc
      _ ≤ C*(K*E) := mul_le_mul_of_nonneg_left hB hC.le
      _ = (C*K)*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE
  have hleft : c*t^(-(hausdorff/walk))*Real.exp (-(C'*E)) ≤
      c*t^(-(hausdorff/walk))*Real.exp (-(C*I)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hl1)) (mul_nonneg hc.le hF)
  have hright : C*t^(-(hausdorff/walk))*Real.exp (-(c*I)) ≤
      C'*t^(-(hausdorff/walk))*Real.exp (-(c*E)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hF)
      (Real.exp_le_exp.mpr hu1) (Real.exp_pos _).le (mul_nonneg (hC.le.trans (le_max_left _ _)) hF)
  obtain ⟨hl,hu⟩ := h t ht x y
  rw [neg_mul] at hl hu
  exact ⟨hleft.trans hl,hu.trans hright⟩

end BCCK.GasketEuclideanHeatBounds
