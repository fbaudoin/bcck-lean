module

public import BCCK.ClosedHalfLineLebesgue
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The even-extension identification of the actual half-line and line L² spaces -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineEvenExtension

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure Line)
local notation "ι" => (Subtype.val : HalfLine → ℝ)

abbrev HalfL2 := Lp ℝ 2 μ
abbrev LineL2 := Lp ℝ 2 ν

private theorem fold_preimage_axis (A : Set HalfLine) :
    axis ⁻¹' (fold ⁻¹' A) = (ι '' A) ∪ (fun r : ℝ ↦ -r) ⁻¹' (ι '' A) := by
  let B := ι '' A
  have hB : B ⊆ Ici 0 := by rintro r ⟨y, _, rfl⟩; exact y.property
  ext r
  have hr : fold (axis r) ∈ A ↔ |r| ∈ B := by
    constructor
    · intro h
      exact ⟨fold (axis r), h, rfl⟩
    · rintro ⟨y, hy, he⟩
      have h : y = fold (axis r) := Subtype.ext he
      rwa [← h]
  change fold (axis r) ∈ A ↔ r ∈ B ∨ -r ∈ B
  rw [hr]
  by_cases h : 0 ≤ r
  · rw [abs_of_nonneg h]
    refine ⟨Or.inl, ?_⟩
    rintro (hp | hn)
    · exact hp
    · have he : r = 0 := le_antisymm (neg_nonneg.mp (hB hn)) h
      simpa only [he, neg_zero] using hn
  · rw [abs_of_neg (lt_of_not_ge h)]
    exact ⟨Or.inr, fun hp ↦ hp.elim (fun h' ↦ (h (hB h')).elim) id⟩

/-- The two halves of line volume each contribute one copy of the actual
half-line measure. Their common endpoint is null. -/
theorem map_fold : (ν).map fold = (2 : ℝ≥0∞) • μ := by
  ext A hA
  rw [Measure.map_apply continuous_fold.measurable hA, smul_apply, smul_eq_mul,
    ClosedHalfLineLebesgue.measure_apply]
  let B := ι '' A
  let N := (fun y : ℝ ↦ -y) ⁻¹' B
  have hB : MeasurableSet B :=
    ClosedHalfLineLebesgue.embedding.measurableSet_image.mpr hA
  have hN : MeasurableSet N := measurable_neg hB
  have hB₀ : B ⊆ Ici 0 := by rintro y ⟨z, _, rfl⟩; exact z.property
  have hj : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
  have hvolN : volume N = volume B := by
    rw [← Measure.map_apply measurable_neg hB, hj.map_eq]
  have hdis : AEDisjoint (volume : Measure ℝ) B N := by
    apply measure_mono_null (t := ({0} : Set ℝ)) _ (measure_singleton 0)
    rintro r ⟨h₀, h₁⟩
    exact le_antisymm (neg_nonneg.mp (hB₀ h₁)) (hB₀ h₀)
  rw [← axisIso.measurePreserving.map_eq, Measure.map_apply axisIso.continuous.measurable
    (continuous_fold.measurable hA)]
  change volume (axis ⁻¹' (fold ⁻¹' A)) = 2 * volume B
  rw [fold_preimage_axis, measure_union₀ hN.nullMeasurableSet hdis, hvolN, two_mul]

theorem quasi_fold : QuasiMeasurePreserving fold ν μ :=
  ⟨continuous_fold.measurable, by
    rw [map_fold]
    exact Measure.smul_absolutelyContinuous⟩

theorem memLp_fold {f : HalfLine → ℝ} (hf : MemLp f 2 μ) : MemLp (f ∘ fold) 2 ν := by
  apply MemLp.comp_of_map _ continuous_fold.measurable.aemeasurable
  rw [map_fold]
  exact hf.smul_measure (by norm_num)

def extendValue (f : HalfL2) : LineL2 :=
  (memLp_fold (Lp.memLp f)).toLp (f ∘ fold)

private theorem coe_extendValue (f : HalfL2) : (extendValue f : Line → ℝ) =ᵐ[ν] f ∘ fold :=
  (memLp_fold (Lp.memLp f)).coeFn_toLp

/-- Unnormalized even extension by the literal folding map. -/
def extend : HalfL2 →ₗ[ℝ] LineL2 where
  toFun := extendValue
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coe_extendValue (f+g), coe_extendValue f, coe_extendValue g,
      Lp.coeFn_add (extendValue f) (extendValue g),
      quasi_fold.ae_eq_comp (Lp.coeFn_add f g)] with x h₁ hf hg h₂ h₃
    change extendValue (f+g) x = (extendValue f + extendValue g : LineL2) x
    exact h₁.trans (h₃.trans (by simpa only [Pi.add_apply, Function.comp_apply, hf, hg] using h₂.symm))
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [coe_extendValue (c • f), coe_extendValue f,
      Lp.coeFn_smul c (extendValue f), quasi_fold.ae_eq_comp (Lp.coeFn_smul c f)]
      with x h₁ hf h₂ h₃
    change extendValue (c • f) x = (c • extendValue f : LineL2) x
    exact h₁.trans (h₃.trans (by simpa only [Pi.smul_apply, Function.comp_apply, hf] using h₂.symm))

theorem coe_extend (f : HalfL2) : (extend f : Line → ℝ) =ᵐ[ν] f ∘ fold :=
  coe_extendValue f

theorem inner_extend (f g : HalfL2) :
    ⟪extend f, extend g⟫_ℝ = 2 * ⟪f, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x : Line, ⟪f (fold x), g (fold x)⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [coe_extend f, coe_extend g] with x hf hg
      rw [hf, hg]
      rfl
    _ = ∫ y : HalfLine, ⟪f y, g y⟫_ℝ ∂(ν).map fold := by
      have hm := (Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g) (𝕜 := ℝ)
      have hmf : AEStronglyMeasurable (fun y : HalfLine ↦ ⟪f y, g y⟫_ℝ) ((ν).map fold) :=
        hm.mono_ac quasi_fold.absolutelyContinuous
      exact (integral_map continuous_fold.measurable.aemeasurable hmf).symm
    _ = _ := by rw [map_fold, integral_smul_measure]; norm_num

theorem norm_sq_extend (f : HalfL2) : ‖extend f‖^2 = 2 * ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_extend, real_inner_self_eq_norm_sq]

/-- The factor 1/√2 makes even extension an isometric linear embedding. -/
def isometry : HalfL2 →ₗᵢ[ℝ] LineL2 where
  toLinearMap := (Real.sqrt 2)⁻¹ • extend
  norm_map' f := by
    change ‖(Real.sqrt 2)⁻¹ • extend f‖ = ‖f‖
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    have he : ‖extend f‖ = Real.sqrt 2 * ‖f‖ := by
      have h := norm_sq_extend f
      have hsum : 0 ≤ Real.sqrt 2 * ‖f‖ := by positivity
      nlinarith [sq_nonneg (‖extend f‖ - Real.sqrt 2 * ‖f‖), norm_nonneg (extend f),
        mul_nonneg (norm_nonneg (extend f)) hsum, congrArg (fun r : ℝ ↦ r * ‖f‖^2) hsq]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, he, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]

end BCCK.ClosedHalfLineEvenExtension
