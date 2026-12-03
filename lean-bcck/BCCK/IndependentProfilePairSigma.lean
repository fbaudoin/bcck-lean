module
public import BCCK.IndependentProfilePair
public import BCCK.IndependentSigmaTonelli
/-! # The independent-pair inequality on the unchanged original sample space

Two original sub-sigma algebras and their actual independence identify diagonal overlap moments
with the genuine product of the trimmed laws. Every real p≥1 is retained, including zero initial
moment and infinite overlap moment. No desired moment inequality or change of sample law is
assumed. The law adapter uses a genuinely jointly evaluable common profile.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentProfilePairSigma
variable {X Ω : Type*} [MeasurableSpace X] [m₀ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsFiniteMeasure P]
  (m₁ m₂ : MeasurableSpace Ω) (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀) (hi : Indep m₁ m₂ P)
  (F G : X × Ω → ℝ≥0∞)
  (hF : @Measurable (X × Ω) ℝ≥0∞ ((inferInstance : MeasurableSpace X).prod m₁) _ F)
  (hG : @Measurable (X × Ω) ℝ≥0∞ ((inferInstance : MeasurableSpace X).prod m₂) _ G)

open IndependentProfilePair

include hF hG hi in
/-- The original diagonal moment equals the independent trimmed product moment. -/
theorem pair_moment (p : ℝ) :
    (∫⁻ ω, (∫⁻ x, F (x,ω)*G (x,ω) ∂μ)^p ∂P) =
      @lintegral (Ω × Ω) (m₁.prod m₂)
        (@Measure.prod Ω Ω m₁ m₂ (P.trim h₁) (P.trim h₂))
        (fun q ↦ (pair μ F G q)^p) := by
  have hm : @Measurable (Ω × Ω) ℝ≥0∞ (m₁.prod m₂) _ (pair μ F G) :=
    @measurable_pair X Ω Ω _ m₁ m₂ μ _ F G hF hG
  have hd := @IndependentSigmaTonelli.lintegral_diag Ω m₀ P _ m₁ m₂ h₁ h₂ hi _ (hm.pow_const p)
  have hp := @lintegral_prod Ω Ω m₁ m₂ (P.trim h₁) (P.trim h₂) _
    (fun q ↦ (pair μ F G q)^p) (hm.pow_const p).aemeasurable
  exact hd.trans hp.symm

include h₁ h₂ hi hF hG in
/-- The source inequality on the SAME original sample space and law. -/
theorem norm_lower (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (he : (fun x ↦ ∫⁻ ω, F (x,ω)*(mass μ F ω)^(p-1) ∂P) =ᵐ[μ]
      fun x ↦ ∫⁻ ω, G (x,ω)*(mass μ G ω)^(p-1) ∂P)
    (hfin : (∫⁻ ω, (mass μ F ω)^p ∂P) ≠ ∞) :
    (μ univ)⁻¹ * (∫⁻ ω, (mass μ F ω)^p ∂P)^(2/p) ≤
      (∫⁻ ω, (∫⁻ x, F (x,ω)*G (x,ω) ∂μ)^p ∂P)^(1/p) := by
  have hMF : @Measurable Ω ℝ≥0∞ m₁ _ (mass μ F) :=
    @measurable_mass X Ω _ m₁ μ _ F hF
  have hMG : @Measurable Ω ℝ≥0∞ m₂ _ (mass μ G) :=
    @measurable_mass X Ω _ m₂ μ _ G hG
  have hsF (x : X) : @Measurable Ω ℝ≥0∞ m₁ _
      (fun ω ↦ F (x,ω)*(mass μ F ω)^(p-1)) := by
    let : MeasurableSpace Ω := m₁
    exact (hF.comp measurable_prodMk_left).mul (hMF.pow_const _)
  have hsG (x : X) : @Measurable Ω ℝ≥0∞ m₂ _
      (fun ω ↦ G (x,ω)*(mass μ G ω)^(p-1)) := by
    let : MeasurableSpace Ω := m₂
    exact (hG.comp measurable_prodMk_left).mul (hMG.pow_const _)
  have hm : @lintegral Ω m₁ (P.trim h₁) (fun ω ↦ (mass μ F ω)^p) =
      ∫⁻ ω, (mass μ F ω)^p ∂P := lintegral_trim h₁ (hMF.pow_const p)
  have he' : (fun x ↦ @lintegral Ω m₁ (P.trim h₁)
      (fun ω ↦ F (x,ω)*(mass μ F ω)^(p-1))) =ᵐ[μ]
      fun x ↦ @lintegral Ω m₂ (P.trim h₂)
        (fun ω ↦ G (x,ω)*(mass μ G ω)^(p-1)) := by
    filter_upwards [he] with x hx
    rw [lintegral_trim h₁ (hsF x),lintegral_trim h₂ (hsG x)]
    exact hx
  have hh := @IndependentProfilePair.norm_lower X Ω Ω _ m₁ m₂ μ _
    (P.trim h₁) _ (P.trim h₂) _ F G hF hG p hp hμ hμfin he' (hm.trans_ne hfin)
  rw [hm,← @pair_moment X Ω _ m₀ μ _ P _ m₁ m₂ h₁ h₂ hi F G hF hG p] at hh
  exact hh

include h₁ h₂ hi hF hG in
/-- Exact extended Lp form on the original probability space, allowing infinite overlap norm. -/
theorem eLpNorm_lower (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (he : (fun x ↦ ∫⁻ ω, F (x,ω)*(mass μ F ω)^(p-1) ∂P) =ᵐ[μ]
      fun x ↦ ∫⁻ ω, G (x,ω)*(mass μ G ω)^(p-1) ∂P)
    (hM : MemLp (mass μ F) (ENNReal.ofReal p) P) :
    (μ univ)⁻¹ * (eLpNorm (mass μ F) (ENNReal.ofReal p) P)^2 ≤
      eLpNorm (fun ω ↦ ∫⁻ x, F (x,ω)*G (x,ω) ∂μ) (ENNReal.ofReal p) P := by
  have hF₀ : @Measurable (X × Ω) ℝ≥0∞
      ((inferInstance : MeasurableSpace X).prod m₀) _ F :=
    hF.mono (MeasurableSpace.prod_mono le_rfl h₁) le_rfl
  have hG₀ : @Measurable (X × Ω) ℝ≥0∞
      ((inferInstance : MeasurableSpace X).prod m₀) _ G :=
    hG.mono (MeasurableSpace.prod_mono le_rfl h₂) le_rfl
  have hMass : @Measurable Ω ℝ≥0∞ m₀ _ (mass μ F) :=
    @measurable_mass X Ω _ m₀ μ _ F hF₀
  have hPair : @Measurable Ω ℝ≥0∞ m₀ _ (fun ω ↦ ∫⁻ x, F (x,ω)*G (x,ω) ∂μ) :=
    (@measurable_pair X Ω Ω _ m₀ m₀ μ _ F G hF₀ hG₀).comp
      ((@measurable_id Ω m₀).prodMk (@measurable_id Ω m₀))
  have hp0 : 0 < p := by linarith
  have hpe : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpow := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hpe hpt
    hMass.aestronglyMeasurable).mp hM
  have hpow' : (∫⁻ ω, (mass μ F ω)^p ∂P) ≠ ∞ := by
    simpa only [ENNReal.toReal_ofReal hp0.le,enorm_eq_self] using hpow.ne
  have h := @norm_lower X Ω _ m₀ μ _ P _ m₁ m₂ h₁ h₂ hi F G hF hG
    p hp hμ hμfin he hpow'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P) hpe hpt hMass.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P) hpe hpt hPair.aestronglyMeasurable]
  simp only [enorm_eq_self,ENNReal.toReal_ofReal hp0.le]
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  convert h using 1
  congr 2
  ring

variable {S : Type*} [MeasurableSpace S]

include h₁ h₂ hi in
/-- Identical laws of actual jointly evaluable profiles discharge the original weighted matching. -/
theorem norm_lower_of_law (E : X × S → ℝ≥0∞) (hE : Measurable E)
    (u v : Ω → S) (hu : @Measurable Ω S m₁ _ u) (hv : @Measurable Ω S m₂ _ v)
    (hLaw : @IdentDistrib Ω Ω S m₀ m₀ _ u v P P) (p : ℝ) (hp : 1 ≤ p)
    (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hfin : (∫⁻ ω, (mass μ (fun z : X × Ω ↦ E (z.1,u z.2)) ω)^p ∂P) ≠ ∞) :
    (μ univ)⁻¹ * (∫⁻ ω, (mass μ (fun z : X × Ω ↦ E (z.1,u z.2)) ω)^p ∂P)^(2/p) ≤
      (∫⁻ ω, (∫⁻ x, E (x,u ω)*E (x,v ω) ∂μ)^p ∂P)^(1/p) := by
  have hF' : @Measurable (X × Ω) ℝ≥0∞
      ((inferInstance : MeasurableSpace X).prod m₁) _ (fun z ↦ E (z.1,u z.2)) := by
    let : MeasurableSpace Ω := m₁
    exact hE.comp (measurable_fst.prodMk (hu.comp measurable_snd))
  have hG' : @Measurable (X × Ω) ℝ≥0∞
      ((inferInstance : MeasurableSpace X).prod m₂) _ (fun z ↦ E (z.1,v z.2)) := by
    let : MeasurableSpace Ω := m₂
    exact hE.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  apply @norm_lower X Ω _ m₀ μ _ P _ m₁ m₂ h₁ h₂ hi
    (fun z ↦ E (z.1,u z.2)) (fun z ↦ E (z.1,v z.2)) hF' hG' p hp hμ hμfin
  · exact ae_of_all μ
      (@IndependentProfilePair.weighted_section_eq_of_law X Ω Ω _ m₀ m₀ μ _ P P S _
        E hE u v hLaw p)
  · exact hfin
end BCCK.IndependentProfilePairSigma
