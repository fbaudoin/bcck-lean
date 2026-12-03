module
public import BCCK.MiddleKernelJensen
public import BCCK.IndependentSigmaTonelli

/-! # The original same-sample replacement of an independent middle kernel -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentSigmaMiddleKernel

variable {X Ω : Type*} [mX : MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (hi : Indep m₁ m₂ P)
  (K : (X × X) × Ω → ℝ≥0∞) (hK : @Measurable _ _ ((mX.prod mX).prod m₂) _ K)
  (g f : X × Ω → ℝ≥0∞)
  (hg : @Measurable _ _ (mX.prod m₁) _ g) (hf : @Measurable _ _ (mX.prod m₁) _ f)

local notation "N" => MiddleKernelJensen.nested μ K g f
local notation "P₁" => P.trim h₁
local notation "P₂" => P.trim h₂

private theorem probability_trim : @IsProbabilityMeasure Ω m₂ P₂ :=
  ⟨(@trim_measurableSet_eq Ω m₂ mΩ P Set.univ h₂ MeasurableSet.univ).trans measure_univ⟩

include h₁ h₂ hi hK hg hf in
/-- The genuine rank-one comparison only replaces the original independent middle interval. -/
theorem lower (p : X → X → ℝ≥0∞)
    (hm : ∀ z y, (∫⁻ ω, K ((z,y),ω) ∂P) = p z y)
    (c : ℝ≥0∞) (v : X → ℝ≥0∞) (hv : Measurable v)
    (hminor : ∀ z y, c*v z*v y ≤ p z y) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, (c*(∫⁻ z, g (z,ω)*v z ∂μ)*(∫⁻ y, v y*f (y,ω) ∂μ)) ^ q ∂P) ≤
      ∫⁻ ω, N (ω,ω) ^ q ∂P := by
  have hM (z y : X) : @lintegral Ω m₂ P₂ (fun ω ↦ K ((z,y),ω)) = p z y := by
    have hMeas : @Measurable Ω _ m₂ _ (fun ω ↦ K ((z,y),ω)) :=
      hK.comp (measurable_const.prodMk (@measurable_id Ω m₂))
    exact (@lintegral_trim Ω m₂ mΩ P h₂ _ hMeas).trans (hm z y)
  have hN : @Measurable (Ω × Ω) ℝ≥0∞ (m₁.prod m₂) _ (fun z ↦ N z ^ q) :=
    (@MiddleKernelJensen.measurable_nested X Ω Ω mX m₁ m₂ μ _ K hK g f hg hf).pow_const _
  have hd := @IndependentSigmaTonelli.lintegral_diag Ω mΩ P _ m₁ m₂ h₁ h₂ hi _ hN
  have hp := @lintegral_prod Ω Ω m₁ m₂ P₁ P₂ _ _ hN.aemeasurable
  have hDN := hd.trans hp.symm
  have hJ := @MiddleKernelJensen.lower_rank_one X Ω Ω mX m₁ m₂ μ _ P₁ P₂
    (@probability_trim Ω mΩ P _ m₂ h₂) K hK g f hg hf p hM c v hv hminor q hq
  let A : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z, g (z,ω)*v z ∂μ
  let B : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, v y*f (y,ω) ∂μ
  have hg' : @Measurable (Ω × X) ℝ≥0∞ (m₁.prod mX) _ (fun u ↦ g (u.2,u.1)*v u.2) :=
    (hg.comp measurable_swap).mul (hv.comp measurable_snd)
  have hf' : @Measurable (Ω × X) ℝ≥0∞ (m₁.prod mX) _ (fun u ↦ v u.2*f (u.2,u.1)) :=
    (hv.comp measurable_snd).mul (hf.comp measurable_swap)
  have hW : @Measurable Ω ℝ≥0∞ m₁ _ (fun ω ↦ (c*A ω * B ω)^q) := by
    let : MeasurableSpace Ω := m₁
    have hA : Measurable A := hg'.lintegral_prod_right'
    have hB : Measurable B := hf'.lintegral_prod_right'
    exact ((hA.const_mul c).mul hB).pow_const _
  have ht := @lintegral_trim Ω m₁ mΩ P h₁ _ hW
  exact ht.ge.trans (hJ.trans_eq hDN.symm)


include h₁ h₂ hi hK hg hf in
/-- Jensen compares the original nested moment with its exact middle-kernel heat average. -/
theorem replace_mean (p : X → X → ℝ≥0∞) (hp : Measurable (Function.uncurry p))
    (hm : ∀ z y, (∫⁻ ω, K ((z,y),ω) ∂P) = p z y) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, (∫⁻ z, g (z,ω)*(∫⁻ y, p z y*f (y,ω) ∂μ) ∂μ) ^ q ∂P) ≤
      ∫⁻ ω, N (ω,ω) ^ q ∂P := by
  have hM (z y : X) : @lintegral Ω m₂ P₂ (fun ω ↦ K ((z,y),ω)) = p z y := by
    have hMeas : @Measurable Ω _ m₂ _ (fun ω ↦ K ((z,y),ω)) :=
      hK.comp (measurable_const.prodMk (@measurable_id Ω m₂))
    exact (@lintegral_trim Ω m₂ mΩ P h₂ _ hMeas).trans (hm z y)
  have hN : @Measurable (Ω × Ω) ℝ≥0∞ (m₁.prod m₂) _ N :=
    @MiddleKernelJensen.measurable_nested X Ω Ω mX m₁ m₂ μ _ K hK g f hg hf
  have hD := @IndependentSigmaTonelli.lintegral_diag Ω mΩ P _ m₁ m₂ h₁ h₂ hi _ (hN.pow_const q)
  let J : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z, g (z,ω)*(∫⁻ y, p z y*f (y,ω) ∂μ) ∂μ
  have hJ : @Measurable Ω ℝ≥0∞ m₁ _ J := by
    let : MeasurableSpace Ω := m₁
    let F : (Ω × X) × X → ℝ≥0∞ := fun v ↦ p v.1.2 v.2*f (v.2,v.1.1)
    have hF : Measurable F :=
      (hp.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hf.comp (measurable_snd.prodMk measurable_fst.fst))
    have hG : Measurable (fun u : Ω × X ↦ g (u.2,u.1) * ∫⁻ y, F (u,y) ∂μ) :=
      (hg.comp measurable_swap).mul hF.lintegral_prod_right'
    exact hG.lintegral_prod_right'
  have hL := @lintegral_trim Ω m₁ mΩ P h₁ _ (hJ.pow_const q)
  refine hL.ge.trans (le_trans ?_ hD.symm.le)
  apply @lintegral_mono Ω m₁ P₁ _ _
  intro a
  let : MeasurableSpace Ω := m₂
  let : IsProbabilityMeasure P₂ := @probability_trim Ω mΩ P _ m₂ h₂
  have hN' : Measurable (fun ω : Ω ↦ N (a,ω)) :=
    hN.comp (measurable_const.prodMk measurable_id)
  have hJens := PositiveIntegralMoment.probability_jensen P₂ q hq _ hN'
  have he : (∫⁻ ω, N (a,ω) ∂P₂) = J a :=
    @MiddleKernelJensen.mean X Ω Ω mX m₁ m₂ μ _ P₂ _ K hK g f hg hf p hM a
  exact (congrArg (· ^ q) he).ge.trans hJens

end BCCK.IndependentSigmaMiddleKernel
