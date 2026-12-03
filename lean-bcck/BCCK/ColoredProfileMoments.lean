module
public import BCCK.ColoredKernelMoment
public import BCCK.PositiveKernelProfiles
public import BCCK.ColoredHeatProfileRate

/-! # Actual original colored moments, order, and spatial profile splitting -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredProfileMoments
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


/-- The actual extended moment of the original stochastic operator. -/
def moment (x : X) (f : X → ℝ≥0∞) (q t : ℝ) : ℝ≥0∞ :=
  if ht : 0 < t then ∫⁻ ω, U 0 t le_rfl ht f (x,ω) ^ q ∂P else 0
local notation "M" => moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

theorem moment_of_pos (x : X) (f : X → ℝ≥0∞) (q t : ℝ) (ht : 0 < t) :
    M x f q t = ∫⁻ ω, U 0 t le_rfl ht f (x,ω) ^ q ∂P := dite_eq_left ht

/-- The earlier heat-profile moment is the literal initial-data specialization. -/
theorem heat_profile_eq (o : X) (q t : ℝ) :
    M o (ColoredHeatProfileSupermultiplicative.profile p dw c C o) q t =
      ColoredHeatProfileSupermultiplicative.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o q t :=
  rfl

local notation "hK" => ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "hU" => fun a t ha ht f hf ↦ NonnegativeKernelOperator.measurable_apply μ (K a t ha ht)
  (hK a t ha ht) f hf

/-- The actual moments preserve order up to the specified positive scalar factor. -/
theorem scale_mono (f g : X → ℝ≥0∞) (hg : Measurable g) (a : ℝ≥0∞)
    (hfg : f ≤ᵐ[μ] fun y ↦ a*g y)
    (x : X) (q : ℝ) (hq : 0 ≤ q) (t : ℝ) (ht : 0 < t) :
    M x f q t ≤ a^q*M x g q t := by
  simp only [moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis _ _ _ _ ht]
  have h : ∀ ω : Ω, U 0 t le_rfl ht f (x,ω) ≤ a*U 0 t le_rfl ht g (x,ω) := by
    intro ω
    exact (PositiveKernelProfiles.mono μ (K 0 t le_rfl ht) f _ hfg x ω).trans_eq
      (PositiveKernelProfiles.scale μ (K 0 t le_rfl ht) (hK 0 t le_rfl ht) a g hg x ω)
  have hm : Measurable (fun ω ↦ U 0 t le_rfl ht g (x,ω)) :=
    (hU 0 t le_rfl ht g hg).comp (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ∫⁻ ω, (a*U 0 t le_rfl ht g (x,ω))^q ∂P :=
      lintegral_mono (fun ω ↦ ENNReal.rpow_le_rpow (h ω) hq)
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
      exact lintegral_const_mul _ (hm.pow_const _)

/-- A lower bound by a scaled source profile preserves the same moment order. -/
theorem scaled_lower (f g : X → ℝ≥0∞) (hf : Measurable f) (a : ℝ≥0∞)
    (hfg : (fun y ↦ a*f y) ≤ᵐ[μ] g)
    (x : X) (q : ℝ) (hq : 0 ≤ q) (t : ℝ) (ht : 0 < t) :
    a^q*M x f q t ≤ M x g q t := by
  simp only [moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis _ _ _ _ ht]
  have hm : Measurable (fun ω ↦ U 0 t le_rfl ht f (x,ω)) :=
    (hU 0 t le_rfl ht f hf).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ ω, (a*U 0 t le_rfl ht f (x,ω))^q ∂P := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
      exact (lintegral_const_mul _ (hm.pow_const _)).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      have h := (PositiveKernelProfiles.scale μ (K 0 t le_rfl ht) (hK 0 t le_rfl ht)
        a f hf x ω).ge.trans (PositiveKernelProfiles.mono μ (K 0 t le_rfl ht) _ g hfg x ω)
      exact ENNReal.rpow_le_rpow h hq

/-- Flat initial data split into the actual data on a set and on its complement. -/
theorem flat_split (S : Set X) (hS : MeasurableSet S) (x : X)
    (q : ℝ) (hq : 0 ≤ q) (t : ℝ) (ht : 0 < t) :
    M x (fun _ ↦ 1) q t ≤ (2 : ℝ≥0∞)^q *
      (M x (S.indicator (fun _ ↦ 1)) q t + M x (Sᶜ.indicator (fun _ ↦ 1)) q t) := by
  simp only [moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis _ _ _ _ ht]
  let f : X → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  let g : X → ℝ≥0∞ := Sᶜ.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hS
  have hg : Measurable g := measurable_const.indicator hS.compl
  have hOne : (fun _ : X ↦ (1 : ℝ≥0∞)) = fun y ↦ f y+g y := by
    funext y
    by_cases hy : y ∈ S
    · have hy' : y ∉ Sᶜ := fun h ↦ h hy
      simp only [f,g,indicator_of_mem hy,indicator_of_notMem hy',add_zero]
    · have hy' : y ∈ Sᶜ := hy
      simp only [f,g,indicator_of_notMem hy,indicator_of_mem hy',zero_add]
  have hfg (ω : Ω) : U 0 t le_rfl ht (fun _ ↦ 1) (x,ω) =
      U 0 t le_rfl ht f (x,ω)+U 0 t le_rfl ht g (x,ω) := by
    rw [hOne]
    exact PositiveKernelProfiles.add μ (K 0 t le_rfl ht) (hK 0 t le_rfl ht) f g hf x ω
  have hfm : Measurable (fun ω ↦ U 0 t le_rfl ht f (x,ω) ^ q) :=
    ((hU 0 t le_rfl ht f hf).comp (measurable_const.prodMk measurable_id)).pow_const _
  have hgm : Measurable (fun ω ↦ U 0 t le_rfl ht g (x,ω) ^ q) :=
    ((hU 0 t le_rfl ht g hg).comp (measurable_const.prodMk measurable_id)).pow_const _
  change _ ≤ (2:ℝ≥0∞)^q * (_ + _)
  calc
    _ ≤ ∫⁻ ω, (2:ℝ≥0∞)^q * (U 0 t le_rfl ht f (x,ω) ^ q+U 0 t le_rfl ht g (x,ω) ^ q) ∂P := by
      apply lintegral_mono
      intro ω
      change U 0 t le_rfl ht (fun _ ↦ 1) (x,ω) ^ q ≤
        (2:ℝ≥0∞)^q*(U 0 t le_rfl ht f (x,ω)^q+U 0 t le_rfl ht g (x,ω)^q)
      rw [hfg ω]
      exact PositiveKernelProfiles.pow_add_le _ _ q hq
    _ = _ := by
      have hm : Measurable (fun ω ↦ U 0 t le_rfl ht f (x,ω) ^ q+U 0 t le_rfl ht g (x,ω) ^ q) :=
        hfm.add hgm
      calc
        _ = (2:ℝ≥0∞)^q * ∫⁻ ω, U 0 t le_rfl ht f (x,ω)^q+U 0 t le_rfl ht g (x,ω)^q ∂P :=
          lintegral_const_mul _ hm
        _ = _ := by
          exact congrArg ((2:ℝ≥0∞)^q * ·)
            (lintegral_add_left hfm (fun ω ↦ U 0 t le_rfl ht g (x,ω)^q))

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- Stochastic completeness gives the fixed-order flat moment lower bound exactly. -/
theorem one_le_flat (x : X) (q : ℝ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    1 ≤ M x (fun _ ↦ 1) q t := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hmean := ColoredNonnegativeKernel.mean_profile μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis 0 t le_rfl ht (fun _ ↦ 1) measurable_const x
  simp only [sub_zero,mul_one] at hmean
  have hh : (∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (HeatL2Operator.integrable_kernel_row μ (p t) (heat.mass t ht) x)
      (ae_of_all μ (heat.nonneg t ht x)),heat.mass t ht x,ENNReal.ofReal_one]
  have hJ := PositiveIntegralMoment.probability_jensen P q hq (fun ω ↦ U 0 t le_rfl ht (fun _ ↦ 1) (x,ω))
    ((hU 0 t le_rfl ht _ measurable_const).comp (measurable_const.prodMk measurable_id))
  rw [hmean,hh,ENNReal.one_rpow] at hJ
  exact hJ.trans_eq (moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis x _ q t ht).symm

/-- Every bounded original profile has finite fixed-order moments. -/
theorem finite (x : X) (f : X → ℝ≥0∞) (hf : Measurable f)
    (a : ℝ≥0∞) (hat : a ≠ ⊤) (hfa : ∀ᵐ y ∂μ, f y ≤ a)
    (q : ℝ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) : M x f q t ≠ ⊤ := by
  obtain ⟨A,E,hA,hE,h⟩ := ColoredKernelMoment.profile_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  have hτ : 0 < σ*t := mul_pos hσ ht
  have hp : Measurable (fun y ↦ ENNReal.ofReal (p (σ*t) x y)) :=
    (heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have he : (∫⁻ y, ENNReal.ofReal (p (σ*t) x y)*f y ∂μ) ≤ a := calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (p (σ*t) x y)*a ∂μ :=
      lintegral_mono_ae (hfa.mono (fun y hy ↦ mul_le_mul' le_rfl hy))
    _ = a := by
      rw [lintegral_mul_const _ hp,← ofReal_integral_eq_lintegral_ofReal
        (HeatL2Operator.integrable_kernel_row μ (p (σ*t)) (heat.mass (σ*t) hτ) x)
        (ae_of_all μ (heat.nonneg (σ*t) hτ x)),heat.mass (σ*t) hτ x,ENNReal.ofReal_one,one_mul]
  have hh := h 0 t le_rfl ht x f hf
  rw [sub_zero] at hh
  rw [moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis x f q t ht]
  exact ((hh.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl he) (zero_le_one.trans hq))).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hat)))).ne
end BCCK.ColoredProfileMoments
