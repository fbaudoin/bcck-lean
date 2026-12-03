module
public import BCCK.ColoredProfileMoments
public import BCCK.HeatProfileSourceMinorization
public import BCCK.CompactToFlatRate

/-! # Exact comparison of the original colored flat-data moments at different points -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredFlatPointComparison
open FundamentalWhiteJoint ColoredNonnegativeKernel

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
local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C


local notation "Aug" => fun a t ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a t)) P


local notation "U" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (K a t ha ht) f



local notation "M" => fun x ↦ ColoredProfileMoments.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
  x (fun _ ↦ 1)

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- Fixed time shifts and a positive constant compare the original flat moments at any two points. -/
theorem exists_comparison (o x : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ L > 1, ∃ k : ℝ≥0∞, 0 < k ∧ k ≠ ⊤ ∧
      ∀ t > 0, k*M o q (t+1) ≤ M x q (t+L) := by
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  obtain ⟨L,hL,h⟩ := HeatProfileSourceMinorization.row p r dw c C hdw hc hC hl hu σ hσ o
  obtain ⟨m,hm,hmin⟩ := h x
  obtain ⟨A,E,hA,hE,hUpper⟩ := ColoredTwoIntervalMoments.upper μ p heat s Q B hB hcont hlaw
    ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis q hq
  let a := ENNReal.ofReal (A*Real.exp E)
  let b := ENNReal.ofReal m
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (mul_pos hA (Real.exp_pos _))
  have hb : 0 < b := ENNReal.ofReal_pos.mpr hm
  have hq0 := zero_le_one.trans hq
  have hat : a ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top
  have haq : 0 < a^q := ENNReal.rpow_pos ha ENNReal.ofReal_ne_top
  have hbq : 0 < b^q := ENNReal.rpow_pos hb ENNReal.ofReal_ne_top
  let k := (a^q)⁻¹*b^q
  have hk : 0 < k := pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_pos.mpr hat).ne' hbq.ne')
  have hkt : k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr haq.ne')
    (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
  refine ⟨L,hL,k,hk,hkt,?_⟩
  intro t ht
  have hL0 := zero_lt_one.trans hL
  have htL := add_pos ht hL0
  have ht1 := add_pos ht zero_lt_one
  let F := U 0 t le_rfl ht (fun _ ↦ 1)
  let W : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, ENNReal.ofReal (p σ o y)*F (y,ω) ∂μ
  have hf : Measurable (fun y ↦ ENNReal.ofReal (p σ o y)) :=
    (heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have hFM : Measurable F := NonnegativeKernelOperator.measurable_apply μ _
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis 0 t le_rfl ht) (fun _ ↦ 1) measurable_const
  have hW : Measurable W := ((hf.comp measurable_snd).mul
    (hFM.comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'
  have hu₁ := hUpper 0 t (t+1) le_rfl ht (lt_add_of_pos_right _ zero_lt_one)
    (fun _ ↦ 1) measurable_const o
  have he₁ : t+1-t = 1 := by ring
  rw [he₁,mul_one,mul_one] at hu₁
  have hWle : M o q (t+1) ≤ a^q*(∫⁻ ω, W ω^q ∂P) := by
    have hEq := ColoredProfileMoments.moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis o (fun _ ↦ 1) q (t+1) ht1
    refine hEq.le.trans (hu₁.trans_eq ?_)
    change (∫⁻ ω, (a*W ω)^q ∂P) = _
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
    exact lintegral_const_mul _ (hW.pow_const _)
  have hl₁ := ColoredTwoIntervalMoments.lower μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis 0 t (t+L) le_rfl ht (lt_add_of_pos_right _ hL0)
    (fun _ ↦ 1) measurable_const x q hq
  have heL : t+L-t = L := by ring
  rw [heL] at hl₁
  have hWge : b^q*(∫⁻ ω, W ω^q ∂P) ≤ M x q (t+L) := by
    have hEq := ColoredProfileMoments.moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis x (fun _ ↦ 1) q (t+L) htL
    refine le_trans ?_ (hl₁.trans_eq hEq.symm)
    have hh : b^q*(∫⁻ ω, W ω^q ∂P) = ∫⁻ ω, (b*W ω)^q ∂P := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
      exact (lintegral_const_mul _ (hW.pow_const _)).symm
    rw [hh]
    apply lintegral_mono
    intro ω
    apply ENNReal.rpow_le_rpow _ hq0
    have hω : Measurable (fun y ↦ ENNReal.ofReal (p σ o y)*F (y,ω)) :=
      hf.mul (hFM.comp (measurable_id.prodMk measurable_const))
    change b*(∫⁻ y, ENNReal.ofReal (p σ o y)*F (y,ω) ∂μ) ≤ _
    rw [← lintegral_const_mul _ hω]
    apply lintegral_mono
    intro y
    change b*(ENNReal.ofReal (p σ o y)*F (y,ω)) ≤ ENNReal.ofReal (p L x y)*F (y,ω)
    rw [← mul_assoc,show b = ENNReal.ofReal m from rfl,← ENNReal.ofReal_mul hm.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hmin y)) le_rfl
  calc
    _ ≤ k*(a^q*(∫⁻ ω, W ω^q ∂P)) := mul_le_mul' le_rfl hWle
    _ = b^q*(∫⁻ ω, W ω^q ∂P) := by
      calc
        _ = ((a^q)⁻¹*a^q)*b^q*(∫⁻ ω, W ω^q ∂P) := by dsimp only [k]; ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel haq.ne' hat,one_mul]
    _ ≤ _ := hWge

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- Any two existing flat logarithmic limits have the same value. -/
theorem rate_eq (o x : X) (q : ℝ) (hq : 1 ≤ q) (ℓₒ ℓₓ : ℝ)
    (ho : Tendsto (fun t ↦ Real.log (M o q t).toReal/t) atTop (𝓝 ℓₒ))
    (hx : Tendsto (fun t ↦ Real.log (M x q t).toReal/t) atTop (𝓝 ℓₓ)) :
    ℓₒ = ℓₓ := by
  have hfin (z : X) (t : ℝ) (ht : 0 < t) : M z q t ≠ ⊤ :=
    ColoredProfileMoments.finite μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis z (fun _ ↦ 1) measurable_const 1 ENNReal.one_ne_top
      (ae_of_all μ (fun _ ↦ le_rfl)) q hq t ht
  have hpos (z : X) (t : ℝ) (ht : 0 < t) : 0 < (M z q t).toReal := by
    have h := ColoredProfileMoments.one_le_flat μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
      β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis z q hq t ht
    exact ENNReal.toReal_pos (zero_lt_one.trans_le h).ne' (hfin z t ht)
  have horder (y z : X) (ℓ₁ ℓ₂ : ℝ)
      (hy : Tendsto (fun t ↦ Real.log (M y q t).toReal/t) atTop (𝓝 ℓ₁))
      (hz : Tendsto (fun t ↦ Real.log (M z q t).toReal/t) atTop (𝓝 ℓ₂)) :
      ℓ₁ ≤ ℓ₂ := by
    obtain ⟨L,hL,k,hk,hkfin,h⟩ := exists_comparison μ p heat s Q B hB hcont hlaw ℱ
      hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis y z q hq
    have hk0 := ENNReal.toReal_pos hk.ne' hkfin
    have hL0 := zero_lt_one.trans hL
    have hright := CompactToFlatRate.translated (fun t ↦ (M z q t).toReal) ℓ₂ L hz
    have hleft := CompactToFlatRate.const_mul (fun t ↦ (M y q (t+1)).toReal) ℓ₁ k.toReal hk0
      ((eventually_gt_atTop (0:ℝ)).mono (fun t ht ↦ hpos y (t+1) (add_pos ht zero_lt_one)))
      (CompactToFlatRate.translated (fun t ↦ (M y q t).toReal) ℓ₁ 1 hy)
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have he := ENNReal.toReal_mono (hfin z (t+L) (add_pos ht hL0)) (h t ht)
    rw [ENNReal.toReal_mul] at he
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (mul_pos hk0 (hpos y (t+1) (add_pos ht zero_lt_one))) he) ht.le
  exact le_antisymm (horder o x ℓₒ ℓₓ ho hx) (horder x o ℓₓ ℓₒ hx ho)

end BCCK.ColoredFlatPointComparison
