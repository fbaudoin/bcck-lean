module
public import BCCK.GasketNormalizedMeasure

/-! # Intrinsic Hausdorff mass bounds for every literal compact cell -/

@[expose] public section
open MeasureTheory
open Set hiding inclusion
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option quotPrecheck false

namespace BCCK.GasketCellMassComparison
open GasketAddresses GasketDilationSpace GasketSpatialCovers GasketInfinitePaths
  GasketSetCorollaries GasketIntrinsicBorel GasketNormalizedMeasure

local notation "I" => GasketIntrinsicMetric.metric
local notation "E" => (@PseudoMetricSpace.toPseudoEMetricSpace Space (I).toPseudoMetricSpace)
local notation "EI" => (@MetricSpace.toEMetricSpace Space I)
local notation "d" => hausdorffExponent
local notation "K" => embeddedCompact

theorem word_dist (a : ℕ → Fin 3) (n : ℕ) (x y : GasketCompactSet.Plane) :
    dist (word a n x) (word a n y) = (1/2:ℝ)^n*dist x y := by
  induction n generalizing x y with
  | zero => simp [word]
  | succ n ih =>
    simp only [word,Function.comp_apply,ih,pow_succ]
    have h : dist (GasketCompactSet.map (a n) x) (GasketCompactSet.map (a n) y) =
        (1/2:ℝ)*dist x y := by
      unfold GasketCompactSet.map
      rw [dist_eq_norm,dist_eq_norm,← smul_sub,add_sub_add_right_eq_sub,norm_smul,
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [h,mul_assoc]

theorem cellMap_dist (n : ℕ) (v : Words n) (x y : Compact) :
    dist (cellMap n v x) (cellMap n v y) = (1/2:ℝ)^n*dist x y :=
  word_dist (extension v) n x.val y.val

private theorem cellMap_injective (n : ℕ) (v : Words n) : Function.Injective (cellMap n v) := by
  intro x y h
  have hd := cellMap_dist n v x y
  rw [h,dist_self,eq_comm,mul_eq_zero] at hd
  exact dist_eq_zero.mp (hd.resolve_left (pow_ne_zero _ (by norm_num)))

private theorem inclusion_injective : Function.Injective inclusion := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : Space ↦ z.val) h)

private def compactPoint (x : Space) (hx : x ∈ embeddedCompact) : Compact := hx.choose

private def cellPoint (n : ℕ) (v : Words n) (x : Space) (hx : x ∈ cell n v) : Compact := hx.choose

private noncomputable def intoCell (n : ℕ) (v : Words n) (x : Space) : Space := by
  classical
  exact if hx : x ∈ embeddedCompact then cellMap n v (compactPoint x hx) else zero

private noncomputable def outOfCell (n : ℕ) (v : Words n) (x : Space) : Space := by
  classical
  exact if hx : x ∈ cell n v then inclusion (cellPoint n v x hx) else zero

private theorem intoCell_apply (n : ℕ) (v : Words n) (x : Compact) :
    intoCell n v (inclusion x) = cellMap n v x := by
  classical
  have hx : inclusion x ∈ K := mem_range_self x
  rw [intoCell,dite_eq_left hx]
  exact congrArg (cellMap n v) (inclusion_injective hx.choose_spec)

private theorem outOfCell_apply (n : ℕ) (v : Words n) (x : Compact) :
    outOfCell n v (cellMap n v x) = inclusion x := by
  classical
  have hx : cellMap n v x ∈ cell n v := mem_range_self x
  rw [outOfCell,dite_eq_left hx]
  exact congrArg inclusion (cellMap_injective n v hx.choose_spec)

private theorem image_into (n : ℕ) (v : Words n) : intoCell n v '' K = cell n v := by
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    rw [intoCell_apply]
    exact mem_range_self y
  · rintro ⟨y,rfl⟩
    exact ⟨inclusion y,mem_range_self y,intoCell_apply n v y⟩

private theorem image_out (n : ℕ) (v : Words n) : outOfCell n v '' (cell n v) = K := by
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    rw [outOfCell_apply]
    exact mem_range_self y
  · rintro ⟨y,rfl⟩
    exact ⟨cellMap n v y,mem_range_self y,outOfCell_apply n v y⟩

private theorem lipOn {F : Space → Space} {A : Set Space} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ A, ∀ y ∈ A, GasketIntrinsicMetric.distance (F x) (F y) ≤
      c*GasketIntrinsicMetric.distance x y) :
    @LipschitzOnWith Space Space E E c.toNNReal F A := by
  apply @LipschitzOnWith.of_dist_le_mul Space Space (I).toPseudoMetricSpace (I).toPseudoMetricSpace
  intro x hx y hy
  change GasketIntrinsicMetric.distance (F x) (F y) ≤ (c.toNNReal:ℝ)*GasketIntrinsicMetric.distance x y
  rw [Real.coe_toNNReal _ hc]
  exact h x hx y hy

private theorem mass_image {F : Space → Space} {A : Set Space} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ A, ∀ y ∈ A, GasketIntrinsicMetric.distance (F x) (F y) ≤
      c*GasketIntrinsicMetric.distance x y) :
    normalized (F '' A) ≤ (ENNReal.ofReal c)^d*normalized A := by
  have H := @LipschitzOnWith.hausdorffMeasure_image_le Space Space EI EI
    (inferInstance : MeasurableSpace Space) compatible
    (inferInstance : MeasurableSpace Space) compatible c.toNNReal F A (lipOn hc h) d exponent_pos.le
  change intrinsicHausdorff (F '' A) ≤ (c.toNNReal:ℝ≥0∞)^d*intrinsicHausdorff A at H
  change normalized (F '' A) ≤ (c.toNNReal:ℝ≥0∞)^d*normalized A
  simp only [normalized,smul_apply,smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl H

/-- Both mass bounds use one geometric constant, uniformly in every finite word. -/
theorem bounds : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (v : Words n),
    1 ≤ (ENNReal.ofReal (C*(2:ℝ)^n))^d * normalized (cell n v) ∧
    normalized (cell n v) ≤ (ENNReal.ofReal C)^d * (3:ℝ≥0∞)⁻¹^n := by
  obtain ⟨C,hC,hComp⟩ := GasketMetricComparison.comparable
  refine ⟨C,hC,fun n v ↦ ⟨?_,?_⟩⟩
  · have H := mass_image (F := outOfCell n v) (A := cell n v)
      (c := C*(2:ℝ)^n) (by positivity) (by
        rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
        rw [outOfCell_apply,outOfCell_apply]
        have hscale : (2:ℝ)^n*((1/2:ℝ)^n*dist x y) = dist x y := by
          rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]
        have hcomp := (hComp (inclusion x) (inclusion y)).2
        change GasketIntrinsicMetric.distance (inclusion x) (inclusion y) ≤ C*dist x y at hcomp
        rw [← mul_assoc] at hscale
        calc
          _ ≤ C*dist x y := hcomp
          _ = (C*(2:ℝ)^n)*dist (cellMap n v x) (cellMap n v y) := by
            rw [cellMap_dist,mul_assoc,← mul_assoc ( (2:ℝ)^n),hscale]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (GasketIntrinsicMetric.euclidean_le _ _) (by positivity))
    rwa [image_out,compact_mass] at H
  · have H := mass_image (F := intoCell n v) (A := K)
      (c := C*(1/2:ℝ)^n) (by positivity) (by
        rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
        rw [intoCell_apply,intoCell_apply]
        calc
          _ ≤ C*dist (cellMap n v x) (cellMap n v y) := (hComp _ _).2
          _ = (C*(1/2:ℝ)^n)*dist (inclusion x) (inclusion y) := by rw [cellMap_dist,mul_assoc]; rfl
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (GasketIntrinsicMetric.euclidean_le _ _) (by positivity))
    rw [image_into,compact_mass,mul_one,ENNReal.ofReal_mul hC.le,
      ENNReal.mul_rpow_of_nonneg _ _ exponent_pos.le,GasketHausdorffFinite.half_factor] at H
    exact H

end BCCK.GasketCellMassComparison
