module
public import BCCK.IndependentProfilePair
public import BCCK.IndependentProfilePairSigma
public import BCCK.KernelProfileDecoder
/-! # The independent-pair inequality from actual Borel spatial profile law

The existing arctangent L² code is genuinely decoded modulo original spatial null sets for EACH
sample. Actual identical profile law therefore discharges every matching condition in the pair
inequality, on product samples and on the SAME original sample space with independent sub-sigmas.
The zero initial moment, p=1 and infinite overlap moment are retained. Nonnegative profiles are
read through ofReal; no point-evaluation measurability or desired moment estimate is assumed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentProfilePairLaw
variable {X Ω₁ Ω₂ : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  (μ : Measure X) [SFinite μ] (P₁ : Measure Ω₁) [SFinite P₁] (P₂ : Measure Ω₂) [SFinite P₂]
  (f : X × Ω₁ → ℝ) (hf : Measurable f) (g : X × Ω₂ → ℝ) (hg : Measurable g)
local instance : MeasurableSpace (KernelProfileDecoder.Code μ) := borel _
local instance : BorelSpace (KernelProfileDecoder.Code μ) := ⟨rfl⟩

/-- The norm inequality follows from the actual Borel profile law, with all original integrals. -/
theorem norm_lower
    (hLaw : @IdentDistrib Ω₁ Ω₂ (KernelProfileDecoder.Code μ) _ _ (borel _)
      (KernelProfileLaw.profile μ f hf) (KernelProfileLaw.profile μ g hg) P₁ P₂)
    (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hfin : (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ)^p ∂P₁) ≠ ∞) :
    (μ univ)⁻¹ * (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ)^p ∂P₁)^(2/p) ≤
      (∫⁻ q, (∫⁻ x, ENNReal.ofReal (f (x,q.1))*ENNReal.ofReal (g (x,q.2)) ∂μ)^p
        ∂P₁.prod P₂)^(1/p) := by
  let u := KernelProfileLaw.profile μ f hf
  let v := KernelProfileLaw.profile μ g hg
  have hu : Measurable u := (KernelProfileLaw.stronglyMeasurable_profile μ f hf).measurable
  have hv : Measurable v := (KernelProfileLaw.stronglyMeasurable_profile μ g hg).measurable
  have hm (ω : Ω₁) :
      IndependentProfilePair.mass μ (fun z : X × Ω₁ ↦ KernelProfileDecoder.decode μ (z.1,u z.2)) ω =
        ∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ :=
    lintegral_congr_ae (KernelProfileDecoder.decode_profile_ae μ f hf ω)
  have hpair (q : Ω₁ × Ω₂) :
      (∫⁻ x, KernelProfileDecoder.decode μ (x,u q.1)*KernelProfileDecoder.decode μ (x,v q.2) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (f (x,q.1))*ENNReal.ofReal (g (x,q.2)) ∂μ :=
    lintegral_congr_ae ((KernelProfileDecoder.decode_profile_ae μ f hf q.1).mul
      (KernelProfileDecoder.decode_profile_ae μ g hg q.2))
  have hfin' : (∫⁻ ω, (IndependentProfilePair.mass μ
      (fun z : X × Ω₁ ↦ KernelProfileDecoder.decode μ (z.1,u z.2)) ω)^p ∂P₁) ≠ ∞ := by
    simpa only [hm] using hfin
  have h := IndependentProfilePair.norm_lower_of_law μ P₁ P₂
    (KernelProfileDecoder.decode μ) (KernelProfileDecoder.measurable_decode μ)
    u v hu hv hLaw p hp hμ hμfin hfin'
  simpa only [hm,hpair] using h

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- The actual Borel profile law gives the same-original-Ω independent-pair inequality. -/
theorem same_original (P : Measure Ω) [IsFiniteMeasure P]
    (m₁ m₂ : MeasurableSpace Ω) (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀) (hi : Indep m₁ m₂ P)
    (f g : X × Ω → ℝ)
    (hF : @Measurable (X × Ω) ℝ ((inferInstance : MeasurableSpace X).prod m₁) _ f)
    (hG : @Measurable (X × Ω) ℝ ((inferInstance : MeasurableSpace X).prod m₂) _ g)
    (hLaw : @IdentDistrib Ω Ω (KernelProfileDecoder.Code μ) m₀ m₀ (borel _)
      (@KernelProfileLaw.profile X _ μ _ Ω m₀ f
        (hF.mono (MeasurableSpace.prod_mono le_rfl h₁) le_rfl))
      (@KernelProfileLaw.profile X _ μ _ Ω m₀ g
        (hG.mono (MeasurableSpace.prod_mono le_rfl h₂) le_rfl)) P P)
    (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hfin : (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ)^p ∂P) ≠ ∞) :
    (μ univ)⁻¹ * (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ)^p ∂P)^(2/p) ≤
      (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω))*ENNReal.ofReal (g (x,ω)) ∂μ)^p ∂P)^(1/p) := by
  have hf₀ : @Measurable (X × Ω) ℝ ((inferInstance : MeasurableSpace X).prod m₀) _ f :=
    hF.mono (MeasurableSpace.prod_mono le_rfl h₁) le_rfl
  have hg₀ : @Measurable (X × Ω) ℝ ((inferInstance : MeasurableSpace X).prod m₀) _ g :=
    hG.mono (MeasurableSpace.prod_mono le_rfl h₂) le_rfl
  let u := @KernelProfileLaw.profile X _ μ _ Ω m₀ f hf₀
  let v := @KernelProfileLaw.profile X _ μ _ Ω m₀ g hg₀
  have hu : @Measurable Ω (KernelProfileDecoder.Code μ) m₁ (borel _) u := by
    let : MeasurableSpace Ω := m₁
    exact (KernelProfileLaw.stronglyMeasurable_profile μ f hF).measurable
  have hv : @Measurable Ω (KernelProfileDecoder.Code μ) m₂ (borel _) v := by
    let : MeasurableSpace Ω := m₂
    exact (KernelProfileLaw.stronglyMeasurable_profile μ g hG).measurable
  have hm (ω : Ω) :
      IndependentProfilePair.mass μ (fun z : X × Ω ↦ KernelProfileDecoder.decode μ (z.1,u z.2)) ω =
        ∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ :=
    lintegral_congr_ae (@KernelProfileDecoder.decode_profile_ae X _ _ μ _ Ω m₀ f hf₀ ω)
  have hpair (ω : Ω) :
      (∫⁻ x, KernelProfileDecoder.decode μ (x,u ω)*KernelProfileDecoder.decode μ (x,v ω) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (f (x,ω))*ENNReal.ofReal (g (x,ω)) ∂μ :=
    lintegral_congr_ae ((@KernelProfileDecoder.decode_profile_ae X _ _ μ _ Ω m₀ f hf₀ ω).mul
      (@KernelProfileDecoder.decode_profile_ae X _ _ μ _ Ω m₀ g hg₀ ω))
  have hfin' : (∫⁻ ω, (IndependentProfilePair.mass μ
      (fun z : X × Ω ↦ KernelProfileDecoder.decode μ (z.1,u z.2)) ω)^p ∂P) ≠ ∞ := by
    simpa only [hm] using hfin
  have h := @IndependentProfilePairSigma.norm_lower_of_law X Ω _ m₀ μ _ P _
    m₁ m₂ h₁ h₂ hi (KernelProfileDecoder.Code μ) (borel _)
    (KernelProfileDecoder.decode μ) (KernelProfileDecoder.measurable_decode μ)
    u v hu hv hLaw p hp hμ hμfin hfin'
  simpa only [hm,hpair] using h

/-- The source moment comparison follows algebraically even for zero/infinite moments. -/
theorem moment_of_inverse_norm (A B m : ℝ≥0∞) (hm : m ≠ 0) (hmt : m ≠ ∞)
    (p : ℝ) (hp : 0 < p) (h : m⁻¹*A^(2/p) ≤ B^(1/p)) :
    A ≤ m^(p/2)*B^(1/2:ℝ) := by
  have hh := mul_le_mul_right h m
  rw [← mul_assoc,ENNReal.mul_inv_cancel hm hmt,one_mul] at hh
  have hroot := ENNReal.rpow_le_rpow hh (div_nonneg hp.le (by norm_num : 0 ≤ (2:ℝ)))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p/2),
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul] at hroot
  have h1 : (2/p)*(p/2) = 1 := by field_simp
  have h2 : (1/p)*(p/2) = (1/2:ℝ) := by field_simp
  simpa only [h1,h2,ENNReal.rpow_one] using hroot

/-- The exact source probability-moment form on the original independent component samples. -/
theorem moment_le
    (hLaw : @IdentDistrib Ω₁ Ω₂ (KernelProfileDecoder.Code μ) _ _ (borel _)
      (KernelProfileLaw.profile μ f hf) (KernelProfileLaw.profile μ g hg) P₁ P₂)
    (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hfin : (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ)^p ∂P₁) ≠ ∞) :
    (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ)^p ∂P₁) ≤ (μ univ)^(p/2) *
      (∫⁻ q, (∫⁻ x, ENNReal.ofReal (f (x,q.1))*ENNReal.ofReal (g (x,q.2)) ∂μ)^p
        ∂P₁.prod P₂)^(1/2:ℝ) :=
  moment_of_inverse_norm _ _ _ hμ hμfin p (zero_lt_one.trans_le hp)
    (norm_lower μ P₁ P₂ f hf g hg hLaw p hp hμ hμfin hfin)
end BCCK.IndependentProfilePairLaw
