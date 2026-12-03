module

public import BCCK.SourceRieszSpectralAgreement
public import PAM.MellinPowerIntegral

/-! # Exact original spectral inverse heat smoothing

The original doubled-time heat estimate, actual semigroup composition and the
exact positive-time Beta integral derive a constant uniform in both input and time.
The inverse domain is derived through the actual original Gamma formula.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.HeatInverseSmoothing

/-- A strictly positive heat-decay coefficient depending only on the structural heat-bound data. -/
def heatConstant (r C : ℝ) : ℝ := Real.sqrt (max (C * 2 ^ (-r)) 0) + 1

/-- This structural coefficient is positive even in degenerate original L² spaces. -/
theorem heatConstant_pos (r C : ℝ) : 0 < heatConstant r C :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)


local notation "P" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu

include hCK in
/-- The actual original L¹-to-L² heat estimate has a uniform structural coefficient. -/
theorem norm_heat_le (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (t : ℝ) (ht : 0 < t) :
    ‖P t f‖ ≤ heatConstant r C * t ^ (-r / 2) * lpNorm (f : X → ℝ) 1 μ := by
  let B := max (C * 2 ^ (-r)) 0
  let N := lpNorm (f : X → ℝ) 1 μ
  have hN : 0 ≤ N := lpNorm_nonneg
  have htN : 0 ≤ t ^ (-r / 2) := Real.rpow_nonneg ht.le _
  have hb := HeatL2Decay.norm_sq_le μ p hp hn hmass hsym r C hu hCK t ht f hf
  rw [Real.mul_rpow (by norm_num) ht.le] at hb
  have hb' : ‖P t f‖ ^ 2 ≤ (C * 2 ^ (-r)) * (N ^ 2 * t ^ (-r)) := by
    simpa only [N, mul_assoc, mul_left_comm, mul_comm] using hb
  have hnorm : ‖P t f‖ ≤ Real.sqrt B * N * t ^ (-r / 2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN) htN)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _), ← Real.rpow_mul_natCast ht.le,
      show (-r / 2) * (2 : ℕ) = -r by norm_num]
    exact hb'.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left (C * 2 ^ (-r)) 0)
        (mul_nonneg (sq_nonneg N) (Real.rpow_nonneg ht.le (-r))))
  calc
    _ ≤ Real.sqrt B * N * t ^ (-r / 2) := hnorm
    _ ≤ heatConstant r C * t ^ (-r / 2) * N := by
      dsimp only [heatConstant, B]
      nlinarith [mul_nonneg hN htN]

/-- The exact positive Beta/Gamma coefficient depends only on order and structural heat data. -/
def smoothingConstant (γ r C : ℝ) : ℝ :=
  heatConstant r C * Real.Gamma (r / 2 - γ) / Real.Gamma (r / 2)

/-- The structural smoothing coefficient is genuinely positive in the exact source order range. -/
theorem smoothingConstant_pos (γ r C : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2) :
    0 < smoothingConstant γ r C := div_pos
      (mul_pos (heatConstant_pos r C) (Real.Gamma_pos_of_pos (sub_pos.mpr hγr)))
      (Real.Gamma_pos_of_pos (hγ.trans hγr))

include hc hCK in
/-- Actual semigroup composition and the Beta integral give the shifted original norm bound. -/
theorem weighted_norm_bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (γ - 1) * ‖P s (P t f)‖) (Ioi 0) ∧
      (Real.Gamma γ)⁻¹ * (∫ s in Ioi (0 : ℝ), s ^ (γ - 1) * ‖P s (P t f)‖) ≤
        smoothingConstant γ r C * t ^ (γ - r / 2) * lpNorm (f : X → ℝ) 1 μ := by
  let N := lpNorm (f : X → ℝ) 1 μ
  let K := heatConstant r C * N
  let F : ℝ → ℝ := fun s ↦ s ^ (γ - 1) * ‖P s (P t f)‖
  let G : ℝ → ℝ := fun s ↦ s ^ (γ - 1) * (s + t) ^ (-(r / 2))
  have hK : 0 ≤ K := mul_nonneg (heatConstant_pos r C).le lpNorm_nonneg
  have hiG : IntegrableOn G (Ioi 0) :=
    PAM.MellinPowerIntegral.integrable_shift γ (r / 2) t hγ hγr ht
  have hm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const (γ - 1)).aestronglyMeasurable).mul
      (HeatLaplaceResolvent.continuous_orbit
        μ p hp hn hmass hsym r C hu hc (P t f)).norm.aestronglyMeasurable
  have hb : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), F s ≤ K * G s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have he := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T f)
      (HeatL2Decay.evolution_comp μ p hp hn hmass hsym r C hu hCK a t ha.le ht.le)
    have hbound := norm_heat_le μ p hp hn hmass hsym r C hu hCK f hf (a + t) (add_pos ha ht)
    change P a (P t f) = P (a + t) f at he
    dsimp only [F, G, K, N]
    rw [he]
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ha.le (γ - 1))
    convert hmul using 1; ring_nf
  have hiF : IntegrableOn F (Ioi 0) := by
    apply (hiG.const_mul K).mono' hm
    filter_upwards [hb, ae_restrict_mem measurableSet_Ioi] with a hb ha
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (norm_nonneg _))]
    exact hb
  refine ⟨hiF, ?_⟩
  have hi := integral_mono_ae hiF (hiG.const_mul K) hb
  rw [integral_const_mul] at hi
  calc
    _ ≤ (Real.Gamma γ)⁻¹ * (K * ∫ a in Ioi (0 : ℝ), G a) :=
      mul_le_mul_of_nonneg_left hi (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le
    _ = K * (t ^ (γ - r / 2) * Real.Gamma (r / 2 - γ) / Real.Gamma (r / 2)) := by
      rw [← mul_assoc, mul_comm (Real.Gamma γ)⁻¹ K, mul_assoc]
      rw [PAM.MellinPowerIntegral.normalized_integral_shift γ (r / 2) t hγ hγr ht]
    _ = _ := by dsimp only [K, N, smoothingConstant]; ring

/-- The actual original spectral inverse of the heat evolution belongs to its domain and smooths. -/
theorem inverse_heat_bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (t : ℝ) (ht : 0 < t) :
    ∃ hd : HeatResolventComplexification.ofReal μ (P t f) ∈
        SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      ‖SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
        ⟨HeatResolventComplexification.ofReal μ (P t f), hd⟩‖ ≤
          smoothingConstant γ r C * t ^ (γ - r / 2) * lpNorm (f : X → ℝ) 1 μ := by
  have hw := weighted_norm_bound μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr f hf t ht
  obtain ⟨hd, heq⟩ := OriginalInverseReal.bochner_gamma μ p hp hn hmass hsym r C hu hc hCK
    (by linarith) γ hγ (P t f) hw.1
  refine ⟨hd, ?_⟩
  rw [heq, OriginalInverseReal.norm_ofReal, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le]
  have hi : ‖∫ a in Ioi (0 : ℝ),
      OriginalInverseReal.weightedHeat μ p hp hn hmass hsym r C hu γ (P t f) a‖ ≤
        ∫ a in Ioi (0 : ℝ), a ^ (γ - 1) * ‖P a (P t f)‖ := by
    apply norm_integral_le_of_norm_le hw.1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    simp only [OriginalInverseReal.weightedHeat, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ha.le _), le_refl]
  exact (mul_le_mul_of_nonneg_left hi
    (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le).trans hw.2

/-- A single explicit positive coefficient works for every actual L¹∩L² input and positive time. -/
theorem uniform_bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2) :
    ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ f : Lp ℝ 2 μ, Integrable (f : X → ℝ) μ →
      ∀ t : ℝ, 0 < t → ∃ hd : HeatResolventComplexification.ofReal μ (P t f) ∈
          SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
        ‖SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
          ⟨HeatResolventComplexification.ofReal μ (P t f), hd⟩‖ ≤
            Cγ * t ^ (γ - r / 2) * lpNorm (f : X → ℝ) 1 μ :=
  ⟨smoothingConstant γ r C, smoothingConstant_pos γ r C hγ hγr,
    inverse_heat_bound μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr⟩

end BCCK.HeatInverseSmoothing

namespace BCCK.SourceHeatInverseSmoothing
open HeatResolventComplexification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "hc" => SourceHeatGeneratorIdentification.orbitContinuous μ p
  k.measurable k.nonneg k.mass k.symmetric r C hu s

/-- The literal given source semigroup satisfies spectral inverse smoothing, with no L∞ premise. -/
theorem bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (t : ℝ) (ht : 0 < t) :
    ∃ hd : ofReal μ (s.operator t.toNNReal f) ∈
        (SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ).domain,
      ‖SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ
        ⟨ofReal μ (s.operator t.toNNReal f), hd⟩‖ ≤
          HeatInverseSmoothing.smoothingConstant γ r C * t ^ (γ - r / 2) *
            lpNorm (f : X → ℝ) 1 μ := by
  have h := HeatInverseSmoothing.inverse_heat_bound μ p
    k.measurable k.nonneg k.mass k.symmetric r C hu hc k.chapman γ hγ hγr f hf t ht
  rw [SourceRieszSpectralAgreement.evolution_eq μ p k r C hu s] at h
  change ∃ hd : ofReal μ (s.operator t.toNNReal f) ∈ SpectralCutoffDomain.domain μ p
      k.measurable k.nonneg k.mass k.symmetric r C hu hc k.chapman γ hγ,
    ‖SpectralCutoffDomain.inverse μ p k.measurable k.nonneg k.mass k.symmetric
      r C hu hc k.chapman γ hγ ⟨ofReal μ (s.operator t.toNNReal f), hd⟩‖ ≤ _
  exact h

/-- The source constant is chosen before every original L¹∩L² function and positive time. -/
theorem uniform_bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2) :
    ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ f : Lp ℝ 2 μ, Integrable (f : X → ℝ) μ →
      ∀ t : ℝ, 0 < t → ∃ hd : ofReal μ (s.operator t.toNNReal f) ∈
          (SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ).domain,
        ‖SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ
          ⟨ofReal μ (s.operator t.toNNReal f), hd⟩‖ ≤
            Cγ * t ^ (γ - r / 2) * lpNorm (f : X → ℝ) 1 μ :=
  ⟨HeatInverseSmoothing.smoothingConstant γ r C,
    HeatInverseSmoothing.smoothingConstant_pos γ r C hγ hγr,
    bound μ p k r C hu s γ hγ hγr⟩

end BCCK.SourceHeatInverseSmoothing
