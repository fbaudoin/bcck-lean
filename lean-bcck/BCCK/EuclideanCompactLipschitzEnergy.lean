module
public import BCCK.EuclideanGaussianDifferenceEnergy
public import BCCK.CompactLipschitzTranslation
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Compact Euclidean Lipschitz tests have uniformly bounded Gaussian energies -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanCompactLipschitzEnergy

open EuclideanGaussianHeat EuclideanGaussianSemigroup

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "γₙ" => stdGaussian (Space n)

theorem integrable_gaussian_norm_sq : Integrable (fun z : Xₙ ↦ ‖z‖^2) γₙ :=
  (memLp_two_iff_integrable_sq_norm (continuous_id.aestronglyMeasurable)).mp
    (IsGaussian.memLp_two_id (μ := γₙ))

/-- The joint squared translation difference is integrable, with explicit
control of its spatial integral at each Gaussian displacement. -/
theorem integrable_translation (g : Xₙ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L g)
    (K : Set Xₙ) (hK : IsCompact K) (hs : ∀ x ∉ K, g x = 0) (a : ℝ) :
    Integrable (fun q : Xₙ × Xₙ ↦ (g (q.2 + a • q.1) - g q.2)^2) ((γₙ).prod νₙ) ∧
      ∀ z : Xₙ, (∫ x, (g (x + a • z) - g x)^2 ∂νₙ) ≤
        (2 * (νₙ).real K * (L:ℝ)^2) * a^2 * ‖z‖^2 := by
  let G (q : Xₙ × Xₙ) := (g (q.2 + a • q.1) - g q.2)^2
  let B := 2 * (νₙ).real K * (L:ℝ)^2
  have hme : Measurable G := by
    have hT : Continuous (fun q : Xₙ × Xₙ ↦ q.2 + a • q.1) := by fun_prop
    exact ((hL.continuous.comp hT).sub (hL.continuous.comp continuous_snd)).measurable.pow_const 2
  have hb (z : Xₙ) : (∫ x, G (z,x) ∂νₙ) ≤ B * a^2 * ‖z‖^2 := by
    have h := (CompactLipschitzTranslation.integral_sq_le n g L hL K hK hs (a • z)).2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    simpa only [B, G, mul_assoc] using h
  have hG : Integrable G ((γₙ).prod νₙ) := by
    apply (integrable_prod_iff hme.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun z ↦
      (CompactLipschitzTranslation.integral_sq_le n g L hL K hK hs (a • z)).1),?_⟩
    apply ((integrable_gaussian_norm_sq n).const_mul (B*a^2)).mono'
      hme.aestronglyMeasurable.norm.integral_prod_right'
    exact Eventually.of_forall (fun z ↦ by
      have hInt : 0 ≤ ∫ x, G (z,x) ∂νₙ := integral_nonneg (fun _ ↦ sq_nonneg _)
      change ‖∫ x, ‖G (z,x)‖ ∂νₙ‖ ≤ _
      simp_rw [show ∀ x : Xₙ, ‖G (z,x)‖ = G (z,x) from
        fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)]
      rw [Real.norm_of_nonneg hInt]
      exact hb z)
  exact ⟨hG,hb⟩

/-- The original finite-time Euclidean energy in joint displacement coordinates. -/
theorem finiteEnergy_eq (f : Lp ℝ 2 νₙ) (g : Xₙ → ℝ) (hg : (f : Xₙ → ℝ) =ᵐ[νₙ] g)
    (L : ℝ≥0) (hL : LipschitzWith L g)
    (K : Set Xₙ) (hK : IsCompact K) (hs : ∀ x ∉ K, g x = 0) (t : ℝ≥0) (ht : 0 < t) :
    SemigroupEnergyEstimates.finiteEnergy (semigroup n).operator t f =
      (∫ z : Xₙ, ∫ x : Xₙ, (g (x + Real.sqrt (2*(t:ℝ)) • z) - g x)^2 ∂νₙ ∂γₙ) / (2*(t:ℝ)) := by
  let a := Real.sqrt (2*(t:ℝ))
  let G (q : Xₙ × Xₙ) := (g (q.2 + a • q.1) - g q.2)^2
  let F (q : Xₙ × Xₙ) := (f (q.2 + a • q.1) - f q.2)^2
  have hG : Integrable G ((γₙ).prod νₙ) := (integrable_translation n g L hL K hK hs a).1
  have hme : Measurable G := by
    have hT : Continuous (fun q : Xₙ × Xₙ ↦ q.2 + a • q.1) := by fun_prop
    exact ((hL.continuous.comp hT).sub (hL.continuous.comp continuous_snd)).measurable.pow_const 2
  have hf : Measurable F := by
    have hm := (Lp.stronglyMeasurable f).measurable
    exact ((hm.comp (by fun_prop)).sub (hm.comp measurable_snd)).pow_const 2
  have hFG : F =ᵐ[(γₙ).prod νₙ] G := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_eq_fun hf hme)).mpr
    apply Eventually.of_forall
    intro z
    have he := (measurePreserving_add_right νₙ (a • z)).quasiMeasurePreserving.ae hg
    filter_upwards [he,hg] with x hx hx'
    simp only [F,G,hx,hx']
  have hF := hG.congr hFG.symm
  rw [EuclideanGaussianDifferenceEnergy.finite_energy n t ht f]
  congr 1
  have hswap : (∫ x, ∫ z, (f x - f (x + a • z))^2 ∂γₙ ∂νₙ) =
      ∫ x, ∫ z, F (z,x) ∂γₙ ∂νₙ := by
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with z
    dsimp [F]
    ring
  rw [hswap]
  rw [← integral_prod_symm _ hF, integral_congr_ae hFG, integral_prod _ hG]

/-- At every positive lag the original Euclidean heat energy is bounded by
the support volume, the squared Lipschitz constant and the Gaussian second moment. -/
theorem finiteEnergy_le (f : Lp ℝ 2 νₙ) (g : Xₙ → ℝ) (hg : (f : Xₙ → ℝ) =ᵐ[νₙ] g)
    (L : ℝ≥0) (hL : LipschitzWith L g)
    (K : Set Xₙ) (hK : IsCompact K) (hs : ∀ x ∉ K, g x = 0) (t : ℝ≥0) (ht : 0 < t) :
    SemigroupEnergyEstimates.finiteEnergy (semigroup n).operator t f ≤
      2 * (νₙ).real K * (L:ℝ)^2 * ∫ z : Xₙ, ‖z‖^2 ∂γₙ := by
  let a := Real.sqrt (2*(t:ℝ))
  let G (q : Xₙ × Xₙ) := (g (q.2 + a • q.1) - g q.2)^2
  let B := 2 * (νₙ).real K * (L:ℝ)^2
  have ha : a^2 = 2*(t:ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨hG,hb⟩ := integrable_translation n g L hL K hK hs a
  simp only [ha] at hb
  rw [finiteEnergy_eq n f g hg L hL K hK hs t ht, div_le_iff₀ (show 0 < 2*(t:ℝ) by positivity)]
  have hN : (∫ z, ∫ x, G (z,x) ∂νₙ ∂γₙ) ≤ ∫ z, B*(2*(t:ℝ))*‖z‖^2 ∂γₙ :=
    integral_mono hG.integral_prod_left ((integrable_gaussian_norm_sq n).const_mul _) hb
  rw [integral_const_mul] at hN
  convert hN using 1
  dsimp [B]
  ring

end BCCK.EuclideanCompactLipschitzEnergy
