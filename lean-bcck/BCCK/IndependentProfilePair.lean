module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
/-! # The real-p independent-pair inequality for literal nonnegative random profiles

Spatial masses and overlaps are genuine extended nonnegative integrals. Tonelli and
Cauchy--Schwarz give the weighted lower estimate; Holder and cancellation give every real p≥1,
including p=1, zero initial moment and infinite overlap moment. No desired pair estimate is
assumed. A common joint measurable profile and identical parameter law discharge the section
expectation matching. The same-profile product-copy theorem has no law-matching premise.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentProfilePair

variable {X Ω₁ Ω₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] (μ : Measure X) [SFinite μ]
  (P₁ : Measure Ω₁) [SFinite P₁] (P₂ : Measure Ω₂) [SFinite P₂]

omit [SFinite μ] in
/-- The extended Cauchy--Schwarz estimate, with no discarded zero/infinite case. -/
theorem square_integral_le (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ)^2 ≤ μ univ * (∫⁻ x, f x^2 ∂μ) := by
  have h := ENNReal.lintegral_mul_norm_pow_le
    (μ := μ) (g := fun _ ↦ (1:ℝ≥0∞)) ((hf.pow_const (2:ℝ)).aemeasurable) aemeasurable_const
    (p := (1/2:ℝ)) (q := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have he (x : X) : (f x^(2:ℝ))^(1/2:ℝ) * (1:ℝ≥0∞)^(1/2:ℝ) = f x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [he,lintegral_const,one_mul] at h
  have hpow := ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (2:ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2:ℝ)),
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul] at hpow
  norm_num only [show (1/2:ℝ)*2 = 1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_two] at hpow
  simpa only [mul_comm] using hpow


/-- The literal nonnegative profile mass on its original sample. -/
def mass (F : X × Ω₁ → ℝ≥0∞) (ω : Ω₁) : ℝ≥0∞ := ∫⁻ x, F (x,ω) ∂μ

/-- Evaluation on independent component samples, without an assumed product law. -/
def pair (F : X × Ω₁ → ℝ≥0∞) (G : X × Ω₂ → ℝ≥0∞) (q : Ω₁ × Ω₂) : ℝ≥0∞ :=
  ∫⁻ x, F (x,q.1) * G (x,q.2) ∂μ

/-- Tonelli and the actual product measure factor every weighted pair expectation. -/
theorem weighted_pair (F : X × Ω₁ → ℝ≥0∞) (G : X × Ω₂ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G)
    (a : Ω₁ → ℝ≥0∞) (b : Ω₂ → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ q, pair μ F G q * a q.1 * b q.2 ∂P₁.prod P₂) =
      ∫⁻ x, (∫⁻ ω, F (x,ω)*a ω ∂P₁) * (∫⁻ ω, G (x,ω)*b ω ∂P₂) ∂μ := by
  let f : (Ω₁ × Ω₂) × X → ℝ≥0∞ := fun q ↦
    (F (q.2,q.1.1)*a q.1.1) * (G (q.2,q.1.2)*b q.1.2)
  have hm : Measurable f := by
    apply ((hF.comp (by fun_prop)).mul (ha.comp (by fun_prop))).mul
      ((hG.comp (by fun_prop)).mul (hb.comp (by fun_prop)))
  have he (q : Ω₁ × Ω₂) : pair μ F G q * a q.1 * b q.2 = ∫⁻ x, f (q,x) ∂μ := by
    dsimp only [pair]
    have hFq : Measurable (fun x : X ↦ F (x,q.1)) := hF.comp measurable_prodMk_right
    have hGq : Measurable (fun x : X ↦ G (x,q.2)) := hG.comp measurable_prodMk_right
    have hfg : Measurable (fun x : X ↦ F (x,q.1)*G (x,q.2)) := hFq.mul hGq
    have hfg' : Measurable (fun x : X ↦ F (x,q.1)*G (x,q.2)*a q.1) := hfg.mul_const _
    rw [← lintegral_mul_const (μ := μ) _ hfg,
      ← lintegral_mul_const (μ := μ) _ hfg']
    apply lintegral_congr
    intro x
    dsimp only [f]
    ring
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hm' : Measurable (fun q : Ω₁ × Ω₂ ↦ f (q,x)) :=
    hm.comp measurable_prodMk_right
  rw [lintegral_prod _ hm'.aemeasurable]
  exact lintegral_lintegral_mul
    ((hF.comp measurable_prodMk_left).mul ha).aemeasurable
    ((hG.comp measurable_prodMk_left).mul hb).aemeasurable

/-- The actual profile mass is measurable on the original sample space. -/
theorem measurable_mass (F : X × Ω₁ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (mass μ F) :=
  (hF.comp measurable_swap).lintegral_prod_right'

/-- The overlap is measurable on the genuine independent product samples. -/
theorem measurable_pair (F : X × Ω₁ → ℝ≥0∞) (G : X × Ω₂ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) : Measurable (pair μ F G) := by
  have h : Measurable (fun q : (Ω₁ × Ω₂) × X ↦ F (q.2,q.1.1)*G (q.2,q.1.2)) :=
    (hF.comp (by fun_prop)).mul (hG.comp (by fun_prop))
  exact h.lintegral_prod_right'

/-- The nonnegative real-power identity remains valid at zero and infinity. -/
theorem mul_rpow_pred (a : ℝ≥0∞) (p : ℝ) (hp : 1 ≤ p) : a*a^(p-1) = a^p := by
  calc
    _ = a^(1:ℝ)*a^(p-1) := by rw [ENNReal.rpow_one]
    _ = a^(1+(p-1)) := (ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)).symm
    _ = _ := by congr 1; ring

/-- Integrating the actual weighted section expectation gives the original p-moment. -/
theorem weighted_mass (F : X × Ω₁ → ℝ≥0∞) (hF : Measurable F) (p : ℝ) (hp : 1 ≤ p) :
    (∫⁻ x, ∫⁻ ω, F (x,ω)*(mass μ F ω)^(p-1) ∂P₁ ∂μ) =
      ∫⁻ ω, (mass μ F ω)^p ∂P₁ := by
  have hm : Measurable (fun q : X × Ω₁ ↦ F q*(mass μ F q.2)^(p-1)) :=
    hF.mul (((measurable_mass μ F hF).pow_const _).comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro ω
  have hFω : Measurable (fun x : X ↦ F (x,ω)) := hF.comp measurable_prodMk_right
  rw [lintegral_mul_const (μ := μ) _ hFω]
  exact mul_rpow_pred _ p hp

/-- Cauchy--Schwarz and literal independence give the weighted lower moment bound. -/
theorem weighted_lower (F : X × Ω₁ → ℝ≥0∞) (G : X × Ω₂ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (p : ℝ) (hp : 1 ≤ p)
    (he : (fun x ↦ ∫⁻ ω, F (x,ω)*(mass μ F ω)^(p-1) ∂P₁) =ᵐ[μ]
      fun x ↦ ∫⁻ ω, G (x,ω)*(mass μ G ω)^(p-1) ∂P₂) :
    (∫⁻ ω, (mass μ F ω)^p ∂P₁)^2 ≤ μ univ *
      ∫⁻ q, pair μ F G q * (mass μ F q.1)^(p-1) * (mass μ G q.2)^(p-1) ∂P₁.prod P₂ := by
  rw [weighted_pair μ P₁ P₂ F G hF hG _ _
    ((measurable_mass μ F hF).pow_const _) ((measurable_mass μ G hG).pow_const _)]
  have hm : Measurable (fun x ↦ ∫⁻ ω, F (x,ω)*(mass μ F ω)^(p-1) ∂P₁) :=
    (hF.mul (((measurable_mass μ F hF).pow_const _).comp measurable_snd)).lintegral_prod_right'
  have hcs := square_integral_le μ _ hm
  rw [weighted_mass μ P₁ F hF p hp] at hcs
  refine hcs.trans_eq ?_
  congr 1
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rw [← hx,pow_two]


omit [SFinite P₁] in
/-- The weighted overlap has the actual Holder upper bound on the product samples. -/
theorem weighted_upper (F : X × Ω₁ → ℝ≥0∞) (G : X × Ω₂ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (p : ℝ) (hp : 1 < p)
    (he : (∫⁻ ω, (mass μ F ω)^p ∂P₁) = ∫⁻ ω, (mass μ G ω)^p ∂P₂) :
    (∫⁻ q, pair μ F G q * (mass μ F q.1)^(p-1) * (mass μ G q.2)^(p-1) ∂P₁.prod P₂) ≤
      (∫⁻ q, (pair μ F G q)^p ∂P₁.prod P₂)^(1/p) *
        (∫⁻ ω, (mass μ F ω)^p ∂P₁)^(2*(p-1)/p) := by
  let q : ℝ := p/(p-1)
  have hpq : p.HolderConjugate q := by
    simpa only [Real.conjExponent] using Real.HolderConjugate.conjExponent hp
  have hFmass := measurable_mass μ F hF
  have hGmass := measurable_mass μ G hG
  let w : Ω₁ × Ω₂ → ℝ≥0∞ := fun z ↦
    (mass μ F z.1)^(p-1) * (mass μ G z.2)^(p-1)
  have hw : Measurable w :=
    ((hFmass.comp measurable_fst).pow_const _).mul
      ((hGmass.comp measurable_snd).pow_const _)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P₁.prod P₂) hpq
    (measurable_pair μ F G hF hG).aemeasurable hw.aemeasurable
  have heq : (p-1)*q = p := by dsimp [q]; field_simp
  have hwq (z : Ω₁ × Ω₂) : w z^q = (mass μ F z.1)^p * (mass μ G z.2)^p := by
    dsimp only [w]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg,
      ← ENNReal.rpow_mul,← ENNReal.rpow_mul,heq]
  have hint : (∫⁻ z, w z^q ∂P₁.prod P₂) = (∫⁻ ω, (mass μ F ω)^p ∂P₁)^2 := by
    simp_rw [hwq]
    have hmprod : Measurable (fun z : Ω₁ × Ω₂ ↦
        (mass μ F z.1)^p * (mass μ G z.2)^p) :=
      ((hFmass.comp measurable_fst).pow_const p).mul
        ((hGmass.comp measurable_snd).pow_const p)
    rw [lintegral_prod (μ := P₁) (ν := P₂) _ hmprod.aemeasurable,
      lintegral_lintegral_mul (hFmass.pow_const p).aemeasurable
        (hGmass.pow_const p).aemeasurable,← he,pow_two]
  have hexp : (2:ℝ)*(1/q) = 2*(p-1)/p := by dsimp [q]; field_simp
  rw [hint,← ENNReal.rpow_two,← ENNReal.rpow_mul,hexp] at h
  simpa only [Pi.mul_apply,w,mul_assoc] using h

/-- Cancellation uses only the finite positive source mass moment, never a finite overlap moment. -/
theorem cancel_moment (a c : ℝ≥0∞) (ha : a ≠ 0) (hat : a ≠ ∞)
    (p : ℝ) (hp : 1 < p)
    (h : a^2 ≤ c*a^(2*(p-1)/p)) : a^(2/p) ≤ c := by
  let e : ℝ := 2*(p-1)/p
  have h1 : 0 ≤ 2/p := div_nonneg (by norm_num) (by linarith)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hsum : 2/p+e = 2 := by dsimp [e]; field_simp; ring
  have heq : a^(2/p)*a^e = a^2 := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1 he,hsum,ENNReal.rpow_two]
  have hg : a^e ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha) hat).ne'
  have hgt : a^e ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg he hat
  change a^2 ≤ c*a^e at h
  rw [← heq] at h
  have hh := mul_le_mul_right h (a^e)⁻¹
  have hh' : a^(2/p)*(a^e*(a^e)⁻¹) ≤ c*(a^e*(a^e)⁻¹) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
  simpa only [ENNReal.mul_inv_cancel hg hgt,mul_one] using hh'

/-- The real-p source inequality, retaining zero mass moment and infinite overlap moment. -/
theorem mass_mul_norm_lower (F : X × Ω₁ → ℝ≥0∞) (G : X × Ω₂ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (p : ℝ) (hp : 1 ≤ p)
    (he : (fun x ↦ ∫⁻ ω, F (x,ω)*(mass μ F ω)^(p-1) ∂P₁) =ᵐ[μ]
      fun x ↦ ∫⁻ ω, G (x,ω)*(mass μ G ω)^(p-1) ∂P₂)
    (hfin : (∫⁻ ω, (mass μ F ω)^p ∂P₁) ≠ ∞) :
    (∫⁻ ω, (mass μ F ω)^p ∂P₁)^(2/p) ≤ μ univ *
      (∫⁻ q, (pair μ F G q)^p ∂P₁.prod P₂)^(1/p) := by
  have hl := weighted_lower μ P₁ P₂ F G hF hG p hp he
  rcases hp.eq_or_lt with h | h
  · subst p
    norm_num only [sub_self,ENNReal.rpow_zero,mul_one,ENNReal.rpow_one,
      div_one,ENNReal.rpow_two] at hl ⊢
    exact hl
  · have hmoment : (∫⁻ ω, (mass μ F ω)^p ∂P₁) = ∫⁻ ω, (mass μ G ω)^p ∂P₂ :=
      (weighted_mass μ P₁ F hF p hp).symm.trans
        ((lintegral_congr_ae he).trans (weighted_mass μ P₂ G hG p hp))
    have hu := weighted_upper μ P₁ P₂ F G hF hG p h hmoment
    have hh := hl.trans (mul_le_mul_right hu (μ univ))
    by_cases hz : (∫⁻ ω, (mass μ F ω)^p ∂P₁) = 0
    · rw [hz,ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    · apply cancel_moment _ _ hz hfin p h
      simpa only [mul_assoc] using hh

/-- The exact inverse spatial-mass form, for the source finite positive spatial measure. -/
theorem norm_lower (F : X × Ω₁ → ℝ≥0∞) (G : X × Ω₂ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (p : ℝ) (hp : 1 ≤ p)
    (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (he : (fun x ↦ ∫⁻ ω, F (x,ω)*(mass μ F ω)^(p-1) ∂P₁) =ᵐ[μ]
      fun x ↦ ∫⁻ ω, G (x,ω)*(mass μ G ω)^(p-1) ∂P₂)
    (hfin : (∫⁻ ω, (mass μ F ω)^p ∂P₁) ≠ ∞) :
    (μ univ)⁻¹ * (∫⁻ ω, (mass μ F ω)^p ∂P₁)^(2/p) ≤
      (∫⁻ q, (pair μ F G q)^p ∂P₁.prod P₂)^(1/p) := by
  have h := mass_mul_norm_lower μ P₁ P₂ F G hF hG p hp he hfin
  have hh := mul_le_mul_right h (μ univ)⁻¹
  have hc : (μ univ)⁻¹ * μ univ = 1 := by
    rw [mul_comm,ENNReal.mul_inv_cancel hμ hμfin]
  rw [← mul_assoc,hc,one_mul] at hh
  exact hh


/-- Literal extended Lp norms retain the infinite-overlap case rather than turning it into0. -/
theorem eLpNorm_lower (F : X × Ω₁ → ℝ≥0∞) (G : X × Ω₂ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (p : ℝ) (hp : 1 ≤ p)
    (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (he : (fun x ↦ ∫⁻ ω, F (x,ω)*(mass μ F ω)^(p-1) ∂P₁) =ᵐ[μ]
      fun x ↦ ∫⁻ ω, G (x,ω)*(mass μ G ω)^(p-1) ∂P₂)
    (hM : MemLp (mass μ F) (ENNReal.ofReal p) P₁) :
    (μ univ)⁻¹ * (eLpNorm (mass μ F) (ENNReal.ofReal p) P₁)^2 ≤
      eLpNorm (pair μ F G) (ENNReal.ofReal p) (P₁.prod P₂) := by
  have hp0 : 0 < p := by linarith
  have hpe : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpow := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hpe hpt
    (measurable_mass μ F hF).aestronglyMeasurable).mp hM
  have hpow' : (∫⁻ ω, (mass μ F ω)^p ∂P₁) ≠ ∞ := by
    simpa only [ENNReal.toReal_ofReal hp0.le,enorm_eq_self] using hpow.ne
  have h := norm_lower μ P₁ P₂ F G hF hG p hp hμ hμfin he hpow'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpe hpt
      (measurable_mass μ F hF).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hpe hpt
      (measurable_pair μ F G hF hG).aestronglyMeasurable]
  simp only [enorm_eq_self,ENNReal.toReal_ofReal hp0.le]
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  convert h using 1
  congr 2
  ring

/-- Two independent component samples of ANY literal joint profile satisfy the source inequality. -/
theorem independent_copies (F : X × Ω₁ → ℝ≥0∞) (hF : Measurable F)
    (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hM : MemLp (mass μ F) (ENNReal.ofReal p) P₁) :
    (μ univ)⁻¹ * (eLpNorm (mass μ F) (ENNReal.ofReal p) P₁)^2 ≤
      eLpNorm (pair μ F F) (ENNReal.ofReal p) (P₁.prod P₁) :=
  eLpNorm_lower μ P₁ P₁ F F hF hF p hp hμ hμfin Filter.EventuallyEq.rfl hM

variable {S : Type*} [MeasurableSpace S]

omit [SFinite P₁] [SFinite P₂] in
/-- A common measurable profile with identical parameter laws gives the weighted section law. -/
theorem weighted_section_eq_of_law (E : X × S → ℝ≥0∞) (hE : Measurable E)
    (u : Ω₁ → S) (v : Ω₂ → S) (hLaw : ProbabilityTheory.IdentDistrib u v P₁ P₂)
    (p : ℝ) (x : X) :
    (∫⁻ ω, E (x,u ω)*(mass μ (fun z : X × Ω₁ ↦ E (z.1,u z.2)) ω)^(p-1) ∂P₁) =
      ∫⁻ ω, E (x,v ω)*(mass μ (fun z : X × Ω₂ ↦ E (z.1,v z.2)) ω)^(p-1) ∂P₂ := by
  let f : S → ℝ≥0∞ := fun s ↦ E (x,s)*(mass μ E s)^(p-1)
  have hf : Measurable f :=
    (hE.comp measurable_prodMk_left).mul ((measurable_mass μ E hE).pow_const _)
  exact (hLaw.comp hf).lintegral_eq

/-- The exact independent-copy inequality from a literal joint profile and its parameter law. -/
theorem norm_lower_of_law (E : X × S → ℝ≥0∞) (hE : Measurable E)
    (u : Ω₁ → S) (v : Ω₂ → S) (hu : Measurable u) (hv : Measurable v)
    (hLaw : ProbabilityTheory.IdentDistrib u v P₁ P₂)
    (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hfin : (∫⁻ ω, (mass μ (fun z : X × Ω₁ ↦ E (z.1,u z.2)) ω)^p ∂P₁) ≠ ∞) :
    (μ univ)⁻¹ * (∫⁻ ω, (mass μ (fun z : X × Ω₁ ↦ E (z.1,u z.2)) ω)^p ∂P₁)^(2/p) ≤
      (∫⁻ q, (∫⁻ x, E (x,u q.1)*E (x,v q.2) ∂μ)^p ∂P₁.prod P₂)^(1/p) := by
  have hF : Measurable (fun z : X × Ω₁ ↦ E (z.1,u z.2)) :=
    hE.comp (measurable_fst.prodMk (hu.comp measurable_snd))
  have hG : Measurable (fun z : X × Ω₂ ↦ E (z.1,v z.2)) :=
    hE.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  apply norm_lower μ P₁ P₂
    (fun z : X × Ω₁ ↦ E (z.1,u z.2)) (fun z : X × Ω₂ ↦ E (z.1,v z.2))
    hF hG p hp hμ hμfin
  · exact ae_of_all μ (weighted_section_eq_of_law μ P₁ P₂ E hE u v hLaw p)
  · exact hfin

end BCCK.IndependentProfilePair
