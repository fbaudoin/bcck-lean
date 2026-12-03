module
public import BCCK.JointCovarianceEnergy

/-! # Integrable deterministic time profiles control genuine source covariance masses -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.DeterministicEnergyProfiles

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
  (ν : Measure Y) [SFinite ν] (μ : Measure X) [SFinite μ]
  (G : Y × X → ℝ) (hG : Measurable G)
  (B : Y → ℝ) (hB : Integrable B ν) (hBn : ∀ᵐ s ∂ν, 0 ≤ B s)

include hB hBn in
omit [SFinite ν] [SFinite μ] in
/-- A true integrable deterministic profile bounds the full time-dependent absolute covariance. -/
theorem colored_le {K : X → X → ℝ≥0∞}
    (hb : ∀ᵐ s ∂ν, AdmissibleTests.energy μ K (fun x ↦ G (s,x)) ≤ ENNReal.ofReal (B s)) :
    AdmissibleJointFields.energy ν μ (K := K) G < ∞ ∧
      (AdmissibleJointFields.energy ν μ (K := K) G).toReal ≤ ∫ s, B s ∂ν := by
  have he : AdmissibleJointFields.energy ν μ (K := K) G ≤
      ENNReal.ofReal (∫ s, B s ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hB hBn]
    exact lintegral_mono_ae hb
  exact ⟨he.trans_lt ENNReal.ofReal_lt_top, (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg_of_ae hBn))⟩

include hG hB in
/-- The original white product squared mass is true integrable and has its real profile bound. -/
theorem white_le
    (hi : ∀ᵐ s ∂ν, Integrable (fun x ↦ G (s,x)^2) μ)
    (hb : ∀ᵐ s ∂ν, (∫ x, G (s,x)^2 ∂μ) ≤ B s) :
    Integrable (fun q ↦ G q^2) (ν.prod μ) ∧
      (∫ q, G q^2 ∂ν.prod μ) ≤ ∫ s, B s ∂ν := by
  have hSM : AEStronglyMeasurable (fun q ↦ G q ^ (2 : ℕ)) (ν.prod μ) :=
    (hG.pow_const (2 : ℕ)).aestronglyMeasurable
  have hmean : Integrable (fun s ↦ ∫ x, G (s,x)^2 ∂μ) ν := by
    apply hB.mono' hSM.integral_prod_right'
    filter_upwards [hb] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _))]
    exact hs
  have hp : Integrable (fun q ↦ G q^2) (ν.prod μ) := by
    apply (integrable_prod_iff hSM).mpr
    refine ⟨hi,?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hmean
  refine ⟨hp,?_⟩
  rw [integral_prod _ hp]
  exact integral_mono_ae hmean hB hb

end BCCK.DeterministicEnergyProfiles
