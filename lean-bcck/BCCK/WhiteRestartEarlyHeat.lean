module
public import BCCK.SignedRestartConditional
public import BCCK.WhiteCompositionAE
public import BCCK.WhiteRawIntervalVersion
public import BCCK.InitialIntervalNoise

/-! The exact early heat propagation of the original canonical white endpoint. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRestartEarlyHeat
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "Z" => FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C
local notation "mX" => (inferInstance : MeasurableSpace X)
local notation "Past" => fun a : ℝ ↦ D.filtration a.toNNReal

/-- For the literal early random kernel profile, the heat propagation is the actual
original conditional mean, with genuine ordinary spatial and sample integrability. -/
theorem conditional (b a T : ℝ) (hb : 0 ≤ b) (ha : b < a) (hT : a < T) (x y : X) :
    let F := fun ω ↦ Z b hb (⟨(T-b,(x,y)),sub_pos.mpr (ha.trans hT)⟩,ω)
    let E := fun ω ↦ ∫ z, p (T-a) x z * Z b hb (⟨(a-b,(z,y)),sub_pos.mpr ha⟩,ω) ∂μ
    (∀ᵐ ω ∂P, Integrable (fun z ↦ p (T-a) x z *
      Z b hb (⟨(a-b,(z,y)),sub_pos.mpr ha⟩,ω)) μ) ∧
      Integrable E P ∧ (P[F | Past a] =ᵐ[P] E) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let hb₁ := hb.trans ha.le
  obtain ⟨G₀,hG₀,he₀⟩ := WhiteRawIntervalVersion.exists_real_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b a hb ha
  obtain ⟨G₁,hG₁,he₁⟩ := WhiteRawIntervalVersion.exists_real_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T hb₁ hT
  let f : X × Ω → ℝ := fun w ↦ G₀ ((w.1,y),w.2)
  let g : X × Ω → ℝ := fun w ↦ G₁ ((x,w.1),w.2)
  have hlo : D.supportedSigma (Ioo b a) ≤ Past a := by
    dsimp only
    rw [← InitialIntervalNoise.augment_initial_eq_filtration D a.toNNReal,Real.coe_toNNReal a hb₁]
    exact (D.supportedSigma_mono measurableSet_Ioo measurableSet_Ioo
      (fun _ h ↦ ⟨hb.trans_lt h.1,h.2⟩)).trans (PAM.IndependenceCompletion.le_augment _)
  have hi : Indep (Past a) (D.supportedSigma (Ioo a T)) P := by
    dsimp only
    rw [← InitialIntervalNoise.augment_initial_eq_filtration D a.toNNReal,Real.coe_toNNReal a hb₁]
    exact indep_of_indep_of_le_right (OriginalIntervalIndependence.independent_augmented D
      (A := Ioo 0 a) (B := Ioo a T) measurableSet_Ioo measurableSet_Ioo
      (disjoint_left.mpr (fun _ h h' ↦ lt_asymm h.2 h'.1)))
      (PAM.IndependenceCompletion.le_augment _)
  have hf : @Measurable _ _ (MeasurableSpace.prod mX (Past a)) _ f := by
    apply (hG₀.mono (MeasurableSpace.prod_mono le_rfl hlo) le_rfl).comp
    exact (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hg : @Measurable _ _ (MeasurableSpace.prod mX (D.supportedSigma (Ioo a T))) _ g :=
    hG₁.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hfa : Measurable f := hf.mono (MeasurableSpace.prod_mono le_rfl (D.filtration.le _)) le_rfl
  have hga : Measurable g := hg.mono
    (MeasurableSpace.prod_mono le_rfl (D.supportedSigma_le _)) le_rfl
  let f₀ : X × Ω → ℝ := fun w ↦ Z b hb (⟨(a-b,(w.1,y)),sub_pos.mpr ha⟩,w.2)
  let g₀ : X × Ω → ℝ := fun w ↦ Z a hb₁ (⟨(T-a,(x,w.1)),sub_pos.mpr hT⟩,w.2)
  have hfm : Measurable f₀ := (FundamentalWhiteInterval.measurable_field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b hb).comp (by fun_prop)
  have hgm : Measurable g₀ := (FundamentalWhiteInterval.measurable_field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a hb₁).comp (by fun_prop)
  obtain ⟨A,R,hA,hR,hMoment⟩ := FundamentalWhiteInterval.moment μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis 2 (by norm_num)
  have h₂f (z : X) : MemLp (fun ω ↦ f (z,ω)) 2 P ∧
      lpNorm (fun ω ↦ f (z,ω)) 2 P ≤ A*Real.exp (R*(a-b))*p (σ*(a-b)) z y := by
    have h := hMoment b hb (⟨(a-b,(z,y)),sub_pos.mpr ha⟩ : Parameter X)
    have he : (fun ω ↦ f (z,ω)) =ᵐ[P] fun ω ↦ f₀ (z,ω) := he₀ z y
    rw [show lpNorm _ 2 P = lpNorm _ 2 P from congrArg ENNReal.toReal (eLpNorm_congr_ae he)]
    exact ⟨(by simpa only [ENNReal.ofReal_ofNat] using h.1.ae_eq he.symm),
      (by simpa only [ENNReal.ofReal_ofNat] using h.2)⟩
  have h₂g (z : X) : MemLp (fun ω ↦ g (z,ω)) 2 P ∧
      lpNorm (fun ω ↦ g (z,ω)) 2 P ≤ A*Real.exp (R*(T-a))*p (σ*(T-a)) x z := by
    have h := hMoment a hb₁ (⟨(T-a,(x,z)),sub_pos.mpr hT⟩ : Parameter X)
    have he : (fun ω ↦ g (z,ω)) =ᵐ[P] fun ω ↦ g₀ (z,ω) := he₁ x z
    rw [show lpNorm _ 2 P = lpNorm _ 2 P from congrArg ENNReal.toReal (eLpNorm_congr_ae he)]
    exact ⟨(by simpa only [ENNReal.ofReal_ofNat] using h.1.ae_eq he.symm),
      (by simpa only [ENNReal.ofReal_ofNat] using h.2)⟩
  have hmean (z : X) : (∫ ω, g (z,ω) ∂P) = p (T-a) x z := by
    rw [integral_congr_ae (he₁ x z)]
    exact FundamentalWhiteInterval.mean μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a hb₁ ⟨(T-a,(x,z)),sub_pos.mpr hT⟩
  have hσ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hσ₀ := mul_pos hσ (sub_pos.mpr ha)
  have hσ₁ := mul_pos hσ (sub_pos.mpr hT)
  let K₀ := A*Real.exp (R*(a-b))
  let K₁ := A*Real.exp (R*(T-a))
  let major : X → ℝ := fun z ↦ (K₀*K₁)*(p (σ*(T-a)) x z*p (σ*(a-b)) z y)
  have hmajor : Integrable major μ :=
    (heat.chapman _ hσ₁ _ hσ₀ x y).1.const_mul _
  have hbound (z : X) :
      lpNorm (fun ω ↦ f (z,ω)) 2 P * lpNorm (fun ω ↦ g (z,ω)) 2 P ≤ major z := by
    calc
      _ ≤ (K₀*p (σ*(a-b)) z y)*(K₁*p (σ*(T-a)) x z) :=
        mul_le_mul (h₂f z).2 (h₂g z).2 lpNorm_nonneg
          (mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le) (heat.nonneg _ hσ₀ _ _))
      _ = _ := by dsimp only [major]; ring
  have hrow : Measurable (p (T-a) x) :=
    heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨hs,_,hEi,hEq⟩ := SignedRestartConditional.conditional μ P (D.filtration.le a.toNNReal)
    (D.supportedSigma_le _) hi f g hf hg _ hrow (fun z ↦ (h₂f z).1) (fun z ↦ (h₂g z).1)
    hmean major hmajor hbound
  have heF : ∀ᵐ ω ∂P, (fun z ↦ f (z,ω)) =ᵐ[μ] fun z ↦ f₀ (z,ω) :=
    (Measure.ae_ae_comm (μ := μ) (ν := P) (measurableSet_eq_fun hfa hfm)).mp
      (ae_of_all μ (fun z ↦ he₀ z y))
  have heG : ∀ᵐ ω ∂P, (fun z ↦ g (z,ω)) =ᵐ[μ] fun z ↦ g₀ (z,ω) :=
    (Measure.ae_ae_comm (μ := μ) (ν := P) (measurableSet_eq_fun hga hgm)).mp
      (ae_of_all μ (fun z ↦ he₁ x z))
  have heP : (fun ω ↦ ∫ z, f (z,ω)*g (z,ω) ∂μ) =ᵐ[P]
      fun ω ↦ ∫ z, g₀ (z,ω)*f₀ (z,ω) ∂μ := by
    filter_upwards [heF,heG] with ω hF hG
    exact integral_congr_ae ((hF.mul hG).mono (fun z h ↦ h.trans (mul_comm _ _)))
  have heE : (fun ω ↦ ∫ z, f (z,ω)*p (T-a) x z ∂μ) =ᵐ[P]
      fun ω ↦ ∫ z, p (T-a) x z*f₀ (z,ω) ∂μ := by
    filter_upwards [heF] with ω hF
    exact integral_congr_ae (hF.mono (fun z h ↦ (congrArg (· * p (T-a) x z) h).trans (mul_comm _ _)))
  have hComp := (WhiteCompositionAE.interval μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b a T hb ha hT x y).2
  refine ⟨?_,hEi.congr heE,(condExp_congr_ae (hComp.trans heP.symm)).trans (hEq.trans heE)⟩
  filter_upwards [hs,heF] with ω hs heF
  exact hs.congr (heF.mono (fun z h ↦ (congrArg (· * p (T-a) x z) h).trans (mul_comm _ _)))

end BCCK.WhiteRestartEarlyHeat
