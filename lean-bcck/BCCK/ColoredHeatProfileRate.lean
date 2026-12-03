module
public import BCCK.ColoredHeatProfileSupermultiplicative
public import BCCK.ShiftedProfileRate

/-! # First Lyapunov step for the actual original colored heat profile -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredHeatProfileRate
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


local notation "G" => ColoredExtendedIntervalKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "U" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (K a t ha ht) f
local notation "V" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (G a t ha ht) f
local notation "mX" => (inferInstance : MeasurableSpace X)





local notation "f" => ColoredHeatProfileSupermultiplicative.profile p dw c C
local notation "M" => ColoredHeatProfileSupermultiplicative.moment μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu D basis

include heat in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
private theorem row_mass (t : ℝ) (ht : 0 < t) (x : X) :
    (∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (HeatL2Operator.integrable_kernel_row μ (p t) (heat.mass t ht) x)
    (ae_of_all μ (heat.nonneg t ht x)),heat.mass t ht x, ENNReal.ofReal_one]

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- Jensen and exact heat composition give the actual diagonal lower bound. -/
theorem lower_diagonal (o : X) (q : ℝ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal (p (t+σ) o o)^q ≤ M o q t := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  have hfm := ColoredHeatProfileSupermultiplicative.measurable_profile μ p heat dw c C o
  have hm := ColoredNonnegativeKernel.mean_profile μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis 0 t le_rfl ht (f o) hfm o
  rw [sub_zero] at hm
  have hu' : Measurable (U 0 t le_rfl ht (f o)) :=
    NonnegativeKernelOperator.measurable_apply μ _
      (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis 0 t le_rfl ht) (f o) hfm
  have hJ := PositiveIntegralMoment.probability_jensen P q hq
    (fun ω ↦ U 0 t le_rfl ht (f o) (o,ω)) (hu'.comp (measurable_const.prodMk measurable_id))
  have hCK := heat.chapman t ht σ hσ o o
  have he : (∫⁻ y, ENNReal.ofReal (p t o y)*f o y ∂μ) = ENNReal.ofReal (p (t+σ) o o) := by
    calc
      _ = ∫⁻ y, ENNReal.ofReal (p t o y*p σ y o) ∂μ := by
        apply lintegral_congr
        intro y
        rw [ENNReal.ofReal_mul (heat.nonneg t ht o y),heat.symmetric σ y o]
        rfl
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hCK.1
          (ae_of_all μ (fun y ↦ mul_nonneg (heat.nonneg t ht o y) (heat.nonneg σ hσ y o))),
          hCK.2]
  rw [hm,he] at hJ
  rw [ColoredHeatProfileSupermultiplicative.moment_posTime μ p heat β r dw c C hdw hc hC γ hγ h2γr hD
    hl hu D basis o q t ht]
  exact hJ

/-- The actual colored heat-profile moments have a finite structural exponential bound. -/
theorem exponential_upper (o : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧ ∀ t > 0, M o q t ≤ ENNReal.ofReal (A*Real.exp (E*t)) := by
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  have hfm := ColoredHeatProfileSupermultiplicative.measurable_profile μ p heat dw c C o
  obtain ⟨A,E,hA,hE,hM⟩ := ColoredKernelMoment.profile_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  let H := C*σ^(-r)
  have hH : 0 < H := mul_pos hC (Real.rpow_pos_of_pos hσ _)
  have hF (y : X) : f o y ≤ ENNReal.ofReal H :=
    ENNReal.ofReal_le_ofReal
      (SubGaussianKernelBounds.uniform_upper p r dw c C hc.le hC.le hu σ hσ o y)
  have hq0 := zero_le_one.trans hq
  refine ⟨(A*H)^q,q*E,Real.rpow_pos_of_pos (mul_pos hA hH) _,mul_pos (zero_lt_one.trans_le hq) hE,?_⟩
  intro t ht
  have htσ := mul_pos hσ ht
  have hrm : Measurable (fun y ↦ ENNReal.ofReal (p (σ*t) o y)) :=
    (heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have hrow : (∫⁻ y, ENNReal.ofReal (p (σ*t) o y)*f o y ∂μ) ≤ ENNReal.ofReal H := calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (p (σ*t) o y)*ENNReal.ofReal H ∂μ :=
      lintegral_mono (fun y ↦ mul_le_mul' le_rfl (hF y))
    _ = _ := by rw [lintegral_mul_const _ hrm,row_mass μ p heat (σ*t) htσ o,one_mul]
  have hB := hM 0 t le_rfl ht o (f o) hfm
  rw [sub_zero] at hB
  rw [ColoredHeatProfileSupermultiplicative.moment_posTime μ p heat β r dw c C hdw hc hC γ hγ h2γr hD
    hl hu D basis o q t ht]
  calc
    _ ≤ (ENNReal.ofReal (A*Real.exp (E*t))*ENNReal.ofReal H)^q :=
      hB.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hrow) hq0)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_pos hA (Real.exp_pos _)).le,
        ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ A*Real.exp (E*t)*H from
          (mul_pos (mul_pos hA (Real.exp_pos (E*t))) hH).le) hq0]
      congr 1
      rw [show A*Real.exp (E*t)*H = (A*H)*Real.exp (E*t) by ring,
        Real.mul_rpow (mul_pos hA hH).le (Real.exp_pos _).le,← Real.exp_mul]
      ring_nf

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- The actual colored compact heat profile has a nonnegative finite real logarithmic rate. -/
theorem exists_rate (o : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ Tendsto (fun t ↦ Real.log (M o q t).toReal/t) atTop (𝓝 ℓ) := by
  obtain ⟨A,E,hA,hE,huP⟩ := exponential_upper μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o q hq
  have hfin (t : ℝ) (ht : 0 < t) : M o q t ≠ ⊤ :=
    ((huP t ht).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨L,hL,k,hk,hkfin,hProd⟩ :=
    ColoredHeatProfileSupermultiplicative.exists_shift μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
      β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis o q hq
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  let d := c*(1+σ)^(-r)
  have hd : 0 < d := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  have hr : 0 ≤ r := (lt_trans (by positivity : 0 < 2*γ) h2γr).le
  have hPoly (t : ℝ) (ht : 1 < t) : d^q*t^(-(q*r)) ≤ (M o q t).toReal := by
    have ht0 := zero_lt_one.trans ht
    have h0 : 0 < t+σ := add_pos ht0 hσ
    have h0' : t+σ ≤ (1+σ)*t := by nlinarith
    have hdiag : d*t^(-r) ≤ p (t+σ) o o := by
      have h := Real.rpow_le_rpow_of_nonpos h0 h0' (neg_nonpos.mpr hr)
      rw [Real.mul_rpow (by positivity : 0 ≤ 1+σ) ht0.le] at h
      have h' := hl (t+σ) h0 o o
      have hgeom := zero_lt_one.trans hdw
      have hγexp : 0 < 1/(dw-1) := by positivity
      simp only [dist_self,Real.zero_rpow hgeom.ne',zero_div,Real.zero_rpow hγexp.ne',
        mul_zero,neg_zero,Real.exp_zero,mul_one] at h'
      have hh : d*t^(-r) ≤ c*(t+σ)^(-r) := by
        simpa only [d,mul_assoc] using mul_le_mul_of_nonneg_left h hc.le
      exact hh.trans h'
    have hq0 := zero_le_one.trans hq
    have hd0 : 0 ≤ d*t^(-r) := (mul_pos hd (Real.rpow_pos_of_pos ht0 (-r))).le
    have hp := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd0 hdiag hq0)
    rw [← ENNReal.ofReal_rpow_of_nonneg (hd0.trans hdiag) hq0] at hp
    have hl := lower_diagonal μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart β r dw c C
      hdw hc hC γ hγ h2γr hD hβ hl hu D basis o q hq t ht0
    have HH := ENNReal.toReal_mono (hfin t ht0) (hp.trans hl)
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hd0 _),
      Real.mul_rpow hd.le (Real.rpow_nonneg ht0.le (-r)),← Real.rpow_mul ht0.le] at HH
    simpa only [neg_mul,mul_comm r q] using HH
  have hUpper (t : ℝ) (ht : 1 < t) : (M o q t).toReal ≤ A*Real.exp (E*t) := by
    have HH := ENNReal.toReal_mono ENNReal.ofReal_ne_top (huP t (zero_lt_one.trans ht))
    rwa [ENNReal.toReal_ofReal (mul_pos hA (Real.exp_pos _)).le] at HH
  have hMult (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
      k.toReal*(M o q a).toReal*(M o q b).toReal ≤ (M o q (a+b+L-1)).toReal := by
    have HH := ENNReal.toReal_mono (hfin _ (by linarith : 0 < a+b+L-1)) (hProd a b ha hb)
    simpa only [ENNReal.toReal_mul] using HH
  exact ShiftedProfileRate.exists_rate (fun t ↦ (M o q t).toReal) L k.toReal (d^q) (q*r) A E
    hL (ENNReal.toReal_pos hk.ne' hkfin) (Real.rpow_pos_of_pos hd _)
    (mul_nonneg (zero_le_one.trans hq) hr) hA hPoly hUpper (fun a ha b hb ↦ hMult a b ha hb)
end BCCK.ColoredHeatProfileRate
