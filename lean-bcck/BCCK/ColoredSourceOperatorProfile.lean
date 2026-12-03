module
public import BCCK.ColoredSourceConditionalFlow
public import BCCK.ColoredThreeIntervalComposition
public import BCCK.SourceKernelConditionalLExp
public import BCCK.SourceRawIntervalIndependence
public import BCCK.SourceHeatProfileLowerArithmetic

/-! Exact original positive operator identities used in the source profile argument. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredSourceOperatorProfile

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hcont : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (Q x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState Q ℱ B)
  (hstart : ∀ x, ∀ᵐ ω ∂Q x, B 0 ω = x)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hβ : 0 ≤ β)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

local notation "M" => fun a t ↦ D.supportedSigma (Ioo a t)
local notation "U" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (K a t ha ht) f
local notation "Avg" => SampleKernelAverage.apply μ
local notation "mX" => (inferInstance : MeasurableSpace X)
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

/-- P158-03. Conditional smoothing for arbitrary independent nonnegative random data. -/
theorem conditional_profile_upper (q : ℝ) (hq : 1 ≤ q) :
    ∃ C₀ > (0:ℝ), ∀ (x : X) (m : {m : MeasurableSpace Ω // m ≤ mΩ})
      (_ : @Indep Ω m.val (M 0 1) mΩ P)
      (f : X × Ω → ℝ≥0∞) (_ : @Measurable _ _ (MeasurableSpace.prod mX m.val) _ f),
      @condLExp Ω mΩ m.val P (fun ω ↦ ConditionalSpatialMoments.average μ (K 0 1 le_rfl zero_lt_one) x f (ω,ω)^q) ≤ᵐ[P]
      (fun ω ↦ (ENNReal.ofReal C₀ * ∫⁻ y, ENNReal.ofReal (p σ x y) * f (y,ω) ∂μ)^q) := by
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨C₁,E,hC₁,_,hMom⟩ := ColoredKernelMoment.kernel_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  let C₀ := C₁*Real.exp E
  have hC₀ : 0 < C₀ := mul_pos hC₁ (Real.exp_pos _)
  refine ⟨C₀,hC₀,?_⟩
  intro x m hi f hf
  obtain ⟨G,hG,_,he⟩ := ColoredRawIntervalVersion.exists_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis 0 1 le_rfl zero_lt_one
  have hM : M 0 1 ≤ mΩ := D.supportedSigma_le _
  have hGa : Measurable G := hG.mono (MeasurableSpace.prod_mono le_rfl hM) le_rfl
  have hKa := ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis 0 1 le_rfl zero_lt_one
  let H := fun y ↦ ENNReal.ofReal (C₀*p σ x y)
  have hpmeas : Measurable (p σ x) :=
    heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  have hp0 (y : X) : 0 < p σ x y :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hσ _)) (Real.exp_pos _)).trans_le (hl σ hσ x y)
  have hMom' (y : X) : (∫⁻ ω, G ((x,y),ω)^q ∂P) ≤ H y ^ q := by
    rw [lintegral_congr_ae ((he x y).mono (fun _ h ↦ congrArg (· ^ q) h))]
    simpa only [H,C₀,sub_zero,mul_one] using hMom 0 1 le_rfl zero_lt_one x y
  have he' := KernelAverageCongruence.average_ae μ P (K 0 1 le_rfl zero_lt_one) G
    hKa hGa x (fun y ↦ (he x y).symm) f
  have hCE := condLExp_congr_ae (mΩ := m.val) (he'.mono (fun _ h ↦ congrArg (· ^ q) h))
  refine hCE.le.trans ((SourceKernelConditionalLExp.upper μ P m.property hM hi G hG f hf x H
    (hpmeas.const_mul C₀).ennreal_ofReal
    (fun y ↦ ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hC₀ (hp0 y)))
    (fun _ ↦ ENNReal.ofReal_ne_top) q hq hMom').trans ?_)
  apply Filter.Eventually.of_forall
  intro ω
  have hMeas : Measurable (fun y ↦ f (y,ω)) := hf.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ y, H y * f (y,ω) ∂μ)^q ≤ _
  rw [show (∫⁻ y, H y * f (y,ω) ∂μ) =
      ENNReal.ofReal C₀ * (∫⁻ y, ENNReal.ofReal (p σ x y) * f (y,ω) ∂μ) by
    simp only [H, ENNReal.ofReal_mul hC₀.le, mul_assoc]
    exact lintegral_const_mul _ (hpmeas.ennreal_ofReal.mul hMeas)]

local notation "moment" => ColoredHeatProfileSupermultiplicative.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- P160-10 and P160-11. Real logarithmic and polynomial lower bounds for the actual heat profile. -/
theorem log_and_polynomial_lower (o : X) (q : ℝ) (hq : 1 ≤ q) :
    (∀ R > 0, ∃ L : ℝ, ∀ t ∈ Ioc (0 : ℝ) R, L ≤ Real.log (moment o q t).toReal) ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t ≥ 1, c₁*t^(-(q*r)) ≤ (moment o q t).toReal := by
  obtain ⟨A,E,_,_,hU⟩ := ColoredHeatProfileRate.exponential_upper μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o q hq
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  refine SourceHeatProfileLowerArithmetic.lower (moment o q) r σ c q
    (lt_trans (by positivity : 0 < 2*γ) h2γr).le hσ hc (zero_le_one.trans hq)
    (fun t ht ↦ ((hU t ht).trans_lt ENNReal.ofReal_lt_top).ne) ?_
  intro t ht
  have h := hl (t+σ) (add_pos ht hσ) o o
  have hdw₀ := zero_lt_one.trans hdw
  have hpow : 0 < 1/(dw-1) := by positivity
  simp only [dist_self,Real.zero_rpow hdw₀.ne',zero_div,Real.zero_rpow hpow.ne',
    mul_zero,neg_zero,Real.exp_zero,mul_one] at h
  exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (zero_le_one.trans hq)).trans
    (ColoredHeatProfileRate.lower_diagonal μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis o q hq t ht)


local notation "HP" => fun T (f : X × Ω → ℝ≥0∞) (z : X × Ω) ↦
  ∫⁻ y, ENNReal.ofReal (p T z.1 y) * f (y,z.2) ∂μ

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- P160-01 through P160-05. Conditional replacement on the literal join of the raw outer noises. -/
theorem conditional_middle (a b d t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hdt : d < t)
    (f v : X → ℝ≥0∞) (hf : Measurable f) (hv : Measurable v) (x : X)
    (k : ℝ≥0∞) (hk : ∀ z y, k*v z*v y ≤ ENNReal.ofReal (p (d-b) z y)) :
    let Y := fun ω ↦ U a t ha ((hab.trans hbd).trans hdt) f (x,ω)
    let J := fun ω ↦ Avg (K d t (ha.trans (hab.trans hbd).le) hdt)
      (HP (d-b) (U a b ha hab f)) (x,ω)
    (@condLExp Ω mΩ (M a b ⊔ M d t) P Y =ᵐ[P] J) ∧
      (fun ω ↦ k * U d t (ha.trans (hab.trans hbd).le) hdt v (x,ω) *
        ∫⁻ y, v y * U a b ha hab f (y,ω) ∂μ) ≤ᵐ[P] @condLExp Ω mΩ (M a b ⊔ M d t) P Y := by
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let hb := ha.trans hab.le
  let hd := ha.trans (hab.trans hbd).le
  have hS : M a b ⊔ M d t ≤ mΩ := sup_le (D.supportedSigma_le _) (D.supportedSigma_le _)
  have hMiddle : M b d ≤ mΩ := D.supportedSigma_le _
  obtain ⟨G₀,hG₀,_,he₀⟩ := ColoredRawIntervalVersion.exists_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a b ha hab
  obtain ⟨G₁,hG₁,_,he₁⟩ := ColoredRawIntervalVersion.exists_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b d hb hbd
  obtain ⟨G₂,hG₂,_,he₂⟩ := ColoredRawIntervalVersion.exists_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis d t hd hdt
  have h0S : @Measurable _ _ (MeasurableSpace.prod (MeasurableSpace.prod mX mX) (M a b ⊔ M d t)) _ G₀ :=
    hG₀.mono (MeasurableSpace.prod_mono le_rfl le_sup_left) le_rfl
  have h2S : @Measurable _ _ (MeasurableSpace.prod (MeasurableSpace.prod mX mX) (M a b ⊔ M d t)) _ G₂ :=
    hG₂.mono (MeasurableSpace.prod_mono le_rfl le_sup_right) le_rfl
  have h0a : Measurable G₀ := h0S.mono (MeasurableSpace.prod_mono le_rfl hS) le_rfl
  have h1a : Measurable G₁ := hG₁.mono (MeasurableSpace.prod_mono le_rfl hMiddle) le_rfl
  have h2a : Measurable G₂ := h2S.mono (MeasurableSpace.prod_mono le_rfl hS) le_rfl
  let F := NonnegativeKernelOperator.apply μ G₀ f
  let g : X × Ω → ℝ≥0∞ := fun q ↦ G₂ ((x,q.1),q.2)
  have hFS : @Measurable _ _ (MeasurableSpace.prod mX (M a b ⊔ M d t)) _ F :=
    @NonnegativeKernelOperator.measurable_apply X Ω mX (M a b ⊔ M d t) μ _ G₀ h0S f hf
  have hgS : @Measurable _ _ (MeasurableSpace.prod mX (M a b ⊔ M d t)) _ g :=
    h2S.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hFa : Measurable F := hFS.mono (MeasurableSpace.prod_mono le_rfl hS) le_rfl
  have hga : Measurable g := hgS.mono (MeasurableSpace.prod_mono le_rfl hS) le_rfl
  let hK := ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
  let Fc := U a b ha hab f
  have hFc : Measurable Fc := NonnegativeKernelOperator.measurable_apply μ _ (hK a b ha hab) f hf
  have hFae (z : X) : (fun ω ↦ F (z,ω)) =ᵐ[P] fun ω ↦ Fc (z,ω) :=
    KernelAverageCongruence.average_ae μ P G₀ _ h0a (hK a b ha hab) z (he₀ z) (fun q ↦ f q.1)
  let A₁ := Avg G₁ F
  let A₂ := U a d ha (hab.trans hbd) f
  have hA₁ : Measurable A₁ := SampleKernelAverage.measurable_apply μ G₁ h1a F hFa
  have hA₂ : Measurable A₂ := NonnegativeKernelOperator.measurable_apply μ _
    (hK a d ha (hab.trans hbd)) f hf
  have hA (z : X) : (fun ω ↦ A₁ (z,ω)) =ᵐ[P] fun ω ↦ A₂ (z,ω) :=
    (SampleKernelAverage.congr_ae μ G₁ h1a F hFa P _ (hK b d hb hbd) Fc hFc he₁ hFae z).trans
      (ColoredNonnegativeKernel.compose_profile μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b d ha hab hbd f hf z).symm
  have hU := (ColoredNonnegativeKernel.compose_profile μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a d t ha (hab.trans hbd) hdt f hf x).trans
    (SampleKernelAverage.congr_ae μ G₂ h2a A₁ hA₁ P _ (hK d t hd hdt) A₂ hA₂ he₂ hA x).symm
  let p₀ := fun z y ↦ ENNReal.ofReal (p (d-b) z y)
  have hMean (z y : X) : (∫⁻ ω, G₁ ((z,y),ω) ∂P) = p₀ z y :=
    (lintegral_congr_ae (he₁ z y)).trans
      (ColoredNonnegativeKernel.mean_kernel μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis b d hb hbd z y)
  have hCE := SourceKernelConditionalLExp.middle μ P hS hMiddle
    (SourceRawIntervalIndependence.middle D a b d t) G₁ hG₁ F hFS g hgS p₀ hMean
  have hEq := (condLExp_congr_ae (mΩ := M a b ⊔ M d t) hU).trans hCE
  have hH (w : X × Ω → ℝ≥0∞) (hw : Measurable w) : Measurable (HP (d-b) w) := by
    have he : Measurable (fun q : (X × Ω) × X ↦ p₀ q.1.1 q.2) :=
      (heat.measurable.comp (measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd))).ennreal_ofReal
    exact (he.mul (hw.comp (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'
  have hHp (z : X) : (fun ω ↦ HP (d-b) F (z,ω)) =ᵐ[P] fun ω ↦ HP (d-b) Fc (z,ω) :=
    KernelAverageCongruence.input_ae μ P (fun q ↦ p₀ q.1.1 q.1.2) z F Fc hFa hFc hFae
  have hJ := SampleKernelAverage.congr_ae μ G₂ h2a _ (hH F hFa) P _ (hK d t hd hdt)
    _ (hH Fc hFc) he₂ hHp x
  refine ⟨hEq.trans hJ, ?_⟩
  have hZ := KernelAverageCongruence.average_ae μ P G₂ _ h2a (hK d t hd hdt) x (he₂ x)
    (fun q ↦ v q.1)
  have hW := KernelAverageCongruence.input_ae μ P (fun q ↦ v q.1.2) x F Fc hFa hFc hFae
  filter_upwards [hEq,hZ,hW] with ω e hz hw
  change (∫⁻ z, g (z,ω) * v z ∂μ) = U d t hd hdt v (x,ω) at hz
  change (∫⁻ y, v y * F (y,ω) ∂μ) = (∫⁻ y, v y * Fc (y,ω) ∂μ) at hw
  exact (show k * U d t hd hdt v (x,ω) * (∫⁻ y, v y * Fc (y,ω) ∂μ) ≤ _ from by
    rw [← hz,← hw,e]
    exact SourceKernelConditionalLExp.rank_one μ F p₀ g v hga hFa hv k hk ω)


local notation "profile" => ColoredHeatProfileSupermultiplicative.profile p dw c C

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- The exact bounded source profile, with ordinary conditional expectation and real lower product. -/
theorem conditional_heat_profile_real (o : X) :
    ∃ (L k : ℝ) (hL : 1 < L), 0 < k ∧ ∀ (a t : ℝ) (ha : 0 < a) (ht : 0 < t),
      let d := a+L
      let T := d+t
      let hd : a < d := lt_add_of_pos_right a (zero_lt_one.trans hL)
      let hT : d < T := lt_add_of_pos_right d ht
      let Y := fun ω ↦ (U 0 T le_rfl (((ha.trans hd).trans hT)) (profile o) (o,ω)).toReal
      let J := fun ω ↦ (Avg (K d T (ha.trans hd).le hT)
        (HP L (U 0 a le_rfl ha (profile o))) (o,ω)).toReal
      Integrable Y P ∧
      (P[Y | M 0 a ⊔ M d T] =ᵐ[P] J) ∧
      (fun ω ↦ k * (U d T (ha.trans hd).le hT (profile o) (o,ω)).toReal *
        (∫⁻ y, profile o y * U 0 a le_rfl ha (profile o) (y,ω) ∂μ).toReal) ≤ᵐ[P] P[Y | M 0 a ⊔ M d T] := by
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  have he : 1 ≤ dw*(1/(dw-1)) := by
    have h0 : 0 < dw-1 := sub_pos.mpr hdw
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀ h0).mpr (by linarith)
  obtain ⟨L,hL,k,hk,hMinor⟩ := HeatProfileMinorization.exists_product_minorization p r dw
    (1/(dw-1)) c C (by positivity) he hc hC hl hu σ hσ o
  refine ⟨L,k,hL,hk,?_⟩
  intro a t ha ht
  let d := a+L
  let T := d+t
  have hd : a < d := by dsimp only [d]; linarith
  have hT : d < T := by dsimp only [T]; linarith
  have ht₀ := (ha.trans hd).trans hT
  have hdur : d-a = L := by dsimp only [d]; ring
  have hfm := ColoredHeatProfileSupermultiplicative.measurable_profile μ p heat dw c C o
  have hRank (z y : X) :
      ENNReal.ofReal k * profile o z * profile o y ≤ ENNReal.ofReal (p (d-a) z y) := by
    rw [hdur, ColoredHeatProfileSupermultiplicative.profile, ColoredHeatProfileSupermultiplicative.profile,
      ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul (mul_nonneg hk.le (heat.nonneg σ hσ o z))]
    exact ENNReal.ofReal_le_ofReal (hMinor z y)
  obtain ⟨hEq,hLo⟩ := conditional_middle μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis 0 a d T le_rfl ha hd hT
    (profile o) (profile o) hfm hfm o (ENNReal.ofReal k) hRank
  rw [hdur] at hEq
  let Y := fun ω ↦ U 0 T le_rfl ht₀ (profile o) (o,ω)
  have hY : Measurable Y :=
    (NonnegativeKernelOperator.measurable_apply μ _
      (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis 0 T le_rfl ht₀)
      _ hfm).comp (measurable_const.prodMk measurable_id)
  obtain ⟨A,E,_,_,hBound⟩ := ColoredHeatProfileRate.exponential_upper μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o 1 le_rfl
  have hFin : (∫⁻ ω, Y ω ∂P) ≠ ⊤ := by
    have h := hBound T ht₀
    rw [ColoredHeatProfileSupermultiplicative.moment_posTime μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
      o 1 T ht₀] at h
    simp only [ENNReal.rpow_one] at h
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hReal := toReal_condLExp (M 0 a ⊔ M d T) hY.aemeasurable hFin
  have hCF := condLExp_ne_top (mΩ := M 0 a ⊔ M d T) hFin
  refine ⟨integrable_toReal_of_lintegral_ne_top hY.aemeasurable hFin,
    hReal.symm.trans (hEq.mono (fun _ h ↦ congrArg ENNReal.toReal h)), ?_⟩
  filter_upwards [hLo,hCF,hReal] with ω hω hfin heq
  have h := ENNReal.toReal_mono hfin hω
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le,heq] using h


/-- The realized two outer profile factors depend on independent original interval noises. -/
theorem weighted_profiles_independent (a b d t : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hbd : b ≤ d) (hdt : d < t) (f v : X → ℝ≥0∞) (hf : Measurable f) (hv : Measurable v) (x : X) :
    IndepFun
      (fun ω ↦ (U d t (ha.trans (hab.le.trans hbd)) hdt v (x,ω)).toReal)
      (fun ω ↦ (∫⁻ y, v y * U a b ha hab f (y,ω) ∂μ).toReal) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hd := ha.trans (hab.le.trans hbd)
  have hA : M a b ≤ mΩ := D.supportedSigma_le _
  have hB' : M d t ≤ mΩ := D.supportedSigma_le _
  obtain ⟨G₀,hG₀,_,he₀⟩ := ColoredRawIntervalVersion.exists_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a b ha hab
  obtain ⟨G₁,hG₁,_,he₁⟩ := ColoredRawIntervalVersion.exists_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis d t hd hdt
  have hG₀a : Measurable G₀ := hG₀.mono (MeasurableSpace.prod_mono le_rfl hA) le_rfl
  have hG₁a : Measurable G₁ := hG₁.mono (MeasurableSpace.prod_mono le_rfl hB') le_rfl
  let F := NonnegativeKernelOperator.apply μ G₀ f
  let W : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, v y * F (y,ω) ∂μ
  let J : Ω → ℝ≥0∞ := fun ω ↦ NonnegativeKernelOperator.apply μ G₁ v (x,ω)
  have hF : @Measurable _ _ (MeasurableSpace.prod mX (M a b)) _ F :=
    @NonnegativeKernelOperator.measurable_apply X Ω mX (M a b) μ _ G₀ hG₀ f hf
  have hW : @Measurable Ω ℝ≥0∞ (M a b) _ W := by
    let : MeasurableSpace Ω := M a b
    exact ((hv.comp measurable_snd).mul (hF.comp measurable_swap)).lintegral_prod_right'
  have hJ : @Measurable Ω ℝ≥0∞ (M d t) _ J :=
    (@NonnegativeKernelOperator.measurable_apply X Ω mX (M d t) μ _ G₁ hG₁ v hv).comp
      (measurable_const.prodMk measurable_id)
  have hi := OriginalIntervalIndependence.independent_supportedSigma D
    (A := Ioo d t) (B := Ioo a b) measurableSet_Ioo measurableSet_Ioo
    (disjoint_left.mpr (fun _ h h' ↦ lt_asymm h.1 (h'.2.trans_le hbd)))
  have hIndep : IndepFun (fun ω ↦ (J ω).toReal) (fun ω ↦ (W ω).toReal) P :=
    indep_of_indep_of_le hi hJ.ennreal_toReal.comap_le hW.ennreal_toReal.comap_le
  let hK := ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
  let Fc := U a b ha hab f
  have hFc : Measurable Fc := NonnegativeKernelOperator.measurable_apply μ _ (hK a b ha hab) f hf
  have heJ := KernelAverageCongruence.average_ae μ P G₁ _ hG₁a (hK d t hd hdt) x (he₁ x)
    (fun q ↦ v q.1)
  have heF (z : X) : (fun ω ↦ F (z,ω)) =ᵐ[P] fun ω ↦ Fc (z,ω) :=
    KernelAverageCongruence.average_ae μ P G₀ _ hG₀a (hK a b ha hab) z (he₀ z) (fun q ↦ f q.1)
  have heW := KernelAverageCongruence.input_ae μ P (fun q ↦ v q.1.2) x F Fc
    (hF.mono (MeasurableSpace.prod_mono le_rfl hA) le_rfl) hFc heF
  exact hIndep.congr (heJ.mono (fun _ h ↦ congrArg ENNReal.toReal h))
    (heW.mono (fun _ h ↦ congrArg ENNReal.toReal h))

end BCCK.ColoredSourceOperatorProfile
