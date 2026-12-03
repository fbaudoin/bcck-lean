module

public import BCCK.WhiteProductNoise
public import BCCK.HeatRows
public import BCCK.JointL2Sections

/-! # Actual spatially smoothed white direction along an original diffusion path -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.WhiteSmoothedPath

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ s > 0, ∀ x, p s x x ≤ C * s ^ (-r))
  (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)

omit μ in
def raw (q : A × (ℝ × X)) : ℝ :=
  (Ioo (0 : ℝ) T).indicator (fun s ↦ p ε (B (T-s).toNNReal q.1) q.2.2) q.2.1

include hp hB in
omit μ [SigmaFinite μ] in
theorem measurable_raw : Measurable (raw p B T ε) := by
  change Measurable ({q : A × (ℝ × X) | q.2.1 ∈ Ioo (0 : ℝ) T}.indicator _)
  apply Measurable.indicator _ (measurable_snd.fst measurableSet_Ioo)
  have hBt : Measurable (fun q : A × (ℝ × X) ↦ B (T-q.2.1).toNNReal q.1) :=
    hB.comp (((measurable_const.sub measurable_snd.fst).real_toNNReal).prodMk measurable_fst)
  exact hp.comp (measurable_const.prodMk (hBt.prodMk measurable_snd.snd))

local instance sigmaFiniteTime : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

local notation "M" => TemporalNoise.timeMeasure.prod μ
local notation "K" => C * 2 ^ (-r) * ε ^ (-r)

include hp hsym hCK hB hC hu hT hε in
theorem energy_le (a : A) :
    (∫⁻ q, ENNReal.ofReal (raw p B T ε (a,q) ^ 2) ∂M) ≤ ENNReal.ofReal (T * K) := by
  have hm : Measurable (fun q : ℝ × X ↦ raw p B T ε (a,q) ^ 2) :=
    ((measurable_raw p hp B hB T ε).comp (measurable_prodMk_left (x := a))).pow_const 2
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
    (Real.rpow_nonneg hε.le _)
  calc
    _ ≤ ∫⁻ s, (Ioo (0 : ℝ) T).indicator (fun _ ↦ ENNReal.ofReal K) s
        ∂TemporalNoise.timeMeasure := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ Ioo (0 : ℝ) T
      · simp only [raw, indicator_of_mem hs]
        let x := B (T-s).toNNReal a
        have hi := (HeatRows.memLp_row μ p hp hsym hCK ε hε x).integrable_sq
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ ↦ sq_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        have hnorm := HeatRows.norm_row_sq_le μ p hp hsym hCK r C hu ε hε x
        rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul] at hnorm
        refine (integral_congr_ae ?_).trans_le hnorm
        filter_upwards [HeatRows.row_ae μ p hp hsym hCK ε hε x] with y hy
        rw [hy, pow_two]
      · simp only [raw, indicator_of_notMem hs, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
          ENNReal.ofReal_zero, lintegral_zero, le_refl]
    _ = ENNReal.ofReal (T * K) := by
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, TemporalNoise.timeMeasure, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (show Ioo (0 : ℝ) T ⊆ Ioi 0 from fun _ h ↦ h.1), Real.volume_Ioo,
        sub_zero, ENNReal.ofReal_mul hT.le, mul_comm]

include hp hsym hCK hB hC hu hT hε in
theorem memLp (a : A) : MemLp (fun q ↦ raw p B T ε (a,q)) 2 M := by
  have hm := (measurable_raw p hp B hB T ε).comp (measurable_prodMk_left (x := a))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  have he := (energy_le μ p hp hsym hCK B hB r C hC hu T ε hT hε a).trans_lt
    ENNReal.ofReal_lt_top
  change (∫⁻ q, ‖raw p B T ε (a,q) ^ 2‖ₑ ∂M) < ∞
  simpa only [Real.enorm_eq_ofReal_abs, abs_sq] using he

local notation "F" => JointL2Sections.field M (raw p B T ε)
  (memLp μ p hp hsym hCK B hB r C hC hu T ε hT hε)

def direction (a : A) : WhiteNoiseSpace.Space μ :=
  (WhiteProductNoise.equivalence μ).symm (F a)

theorem direction_ae (a : A) :
    WhiteProductNoise.equivalence μ (direction μ p hp hsym hCK B hB r C hC hu T ε hT hε a)
      =ᵐ[M] fun q ↦ raw p B T ε (a,q) := by
  simp only [direction, LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

theorem stronglyMeasurable_direction [IsSeparable M] :
    StronglyMeasurable (direction μ p hp hsym hCK B hB r C hC hu T ε hT hε) :=
  (WhiteProductNoise.equivalence μ).symm.continuous.comp_stronglyMeasurable
    (JointL2Sections.stronglyMeasurable_section M (raw p B T ε)
      (measurable_raw p hp B hB T ε)
      (memLp μ p hp hsym hCK B hB r C hC hu T ε hT hε))

theorem norm_direction_le (a : A) :
    ‖direction μ p hp hsym hCK B hB r C hC hu T ε hT hε a‖ ≤ Real.sqrt (T * K) := by
  rw [direction, LinearIsometryEquiv.norm_map, ← Real.sqrt_sq (norm_nonneg (F a))]
  apply Real.sqrt_le_sqrt
  rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  have hi := (memLp μ p hp hsym hCK B hB r C hC hu T ε hT hε a).integrable_sq
  rw [integral_congr_ae ((MemLp.coeFn_toLp (memLp μ p hp hsym hCK B hB r C hC hu
    T ε hT hε a)).mono (fun q h ↦ by
      change F a q = raw p B T ε (a,q) at h
      rw [h]))]
  simp only [← pow_two]
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ ↦ sq_nonneg _))]
    exact energy_le μ p hp hsym hCK B hB r C hC hu T ε hT hε a
  · exact mul_nonneg hT.le (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg hε.le _))

end BCCK.WhiteSmoothedPath
