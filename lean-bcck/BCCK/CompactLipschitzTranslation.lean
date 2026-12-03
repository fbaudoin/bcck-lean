module
public import BCCK.EuclideanSourceGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A uniform spatial (L²) bound for translated differences of compact Lipschitz functions -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.CompactLipschitzTranslation

variable (n : ℕ)
local notation "Xₙ" => EuclideanSourceGeometry.Space n
local notation "νₙ" => (volume : Measure (EuclideanSourceGeometry.Space n))

/-- Translating a compactly supported Lipschitz function yields a squared
(L²) difference bounded by the translation norm squared and twice its support volume. -/
theorem integral_sq_le (f : Xₙ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (K : Set Xₙ) (hK : IsCompact K) (hs : ∀ x ∉ K, f x = 0) (a : Xₙ) :
    Integrable (fun x ↦ (f (x+a) - f x)^2) νₙ ∧
    (∫ x, (f (x+a) - f x)^2 ∂νₙ) ≤
      2 * ((νₙ).real K) * (L:ℝ)^2 * ‖a‖^2 := by
  let U := K ∪ (fun x ↦ x+a) ⁻¹' K
  have hK' := hK.measurableSet
  have hU : MeasurableSet U := hK'.union (hK'.preimage (by fun_prop))
  have ht : νₙ ((fun x : Xₙ ↦ x+a) ⁻¹' K) = νₙ K := by
    exact (measurePreserving_add_right νₙ a).measure_preimage hK'.nullMeasurableSet
  have hμU : νₙ U ≤ νₙ K + νₙ K := (measure_union_le _ _).trans_eq (congrArg (νₙ K + ·) ht)
  have hKfin : νₙ K ≠ ∞ := hK.measure_lt_top.ne
  have hfin : νₙ U ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hKfin,hKfin⟩) hμU
  let M := (L:ℝ)^2 * ‖a‖^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD (x : Xₙ) : (f (x+a)-f x)^2 ≤ U.indicator (fun _ ↦ M) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      have hd := hL.dist_le_mul (x+a) x
      rw [show dist (x+a) x = ‖a‖ by rw [dist_eq_norm,add_sub_cancel_left], Real.dist_eq] at hd
      have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd
      simpa only [sq_abs,mul_pow,M] using h
    · rw [indicator_of_notMem hx]
      rw [hs x (fun hxK ↦ hx (Or.inl hxK)), hs (x+a) (fun hxK ↦ hx (Or.inr hxK))]
      norm_num
  have hI : Integrable (U.indicator (fun _ ↦ M)) νₙ :=
    (integrable_indicator_iff hU).mpr (integrableOn_const hfin)
  have hme : AEStronglyMeasurable (fun x ↦ (f (x+a)-f x)^2) νₙ := by
    have h : Continuous (fun x ↦ (f (x+a)-f x)^2) :=
      ((hL.continuous.comp (continuous_id.add continuous_const)).sub hL.continuous).pow 2
    exact h.measurable.aestronglyMeasurable
  have hDint : Integrable (fun x ↦ (f (x+a)-f x)^2) νₙ := by
    apply hI.mono' hme
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hD x
  refine ⟨hDint,?_⟩
  calc
    _ ≤ ∫ x, U.indicator (fun _ ↦ M) x ∂νₙ := integral_mono hDint hI hD
    _ = (νₙ).real U * M := by rw [integral_indicator hU, setIntegral_const, smul_eq_mul]
    _ ≤ (νₙ K + νₙ K).toReal * M :=
      mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hKfin,hKfin⟩) hμU) hM
    _ = _ := by rw [ENNReal.toReal_add hKfin hKfin]; dsimp [M, Measure.real]; ring

end BCCK.CompactLipschitzTranslation
