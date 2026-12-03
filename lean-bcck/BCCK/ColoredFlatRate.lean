module
public import BCCK.ColoredProfileMoments
public import BCCK.ColoredFlatTailMoment
public import BCCK.CompactToFlatRate

/-! # The actual colored flat logarithmic rate from the restricted diagonal bound -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredFlatRate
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




local notation "M" => ColoredProfileMoments.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "f" => ColoredHeatProfileSupermultiplicative.profile p dw c C
local notation "one" => (fun _ : X ↦ (1 : ℝ≥0∞))
local notation "I" => fun S : Set X ↦ Set.indicator S one

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- The source compact-to-flat step on the actual original colored solution,
using the explicit restricted moment comparison of its literal averages. -/
theorem of_restricted (o : X) (q : ℝ) (hq : 1 ≤ q) (dh CV cv : ℝ) (hCV : 0 < CV) (hcv : 0 < cv)
    (hLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cv*R^dh) ≤ μ (Metric.ball x R))
    (hUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
    (A : ℝ) (hA : 0 < A)
    (hComp : ∀ S : Set X, MeasurableSet S → μ S ≠ 0 → μ S ≠ ⊤ → ∀ t > (1/2:ℝ),
       M o (I S) q t ≤ ENNReal.ofReal A*(μ S)^(q/2)*(M o (f o) q (2*t-1))^(1/2:ℝ)) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      Tendsto (fun t ↦ Real.log (M o (f o) q t).toReal/t) atTop (𝓝 ℓ) ∧
      Tendsto (fun t ↦ Real.log (M o one q t).toReal/t) atTop (𝓝 ℓ) := by
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  let b (t : ℝ) : ℝ := (M o one q t).toReal
  let a (t : ℝ) : ℝ := (M o (f o) q t).toReal
  have hActual (t : ℝ) :
      M o (f o) q t = ColoredHeatProfileSupermultiplicative.moment μ p heat β r dw c C hdw hc hC
        γ hγ h2γr hD hl hu D basis o q t :=
    ColoredProfileMoments.heat_profile_eq μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o q t
  obtain ⟨ℓ,hℓ,hRate⟩ := ColoredHeatProfileRate.exists_rate μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis o q hq
  have hrate : Tendsto (fun t ↦ Real.log (a t)/t) atTop (𝓝 ℓ) := by
    simp only [a,hActual]
    exact hRate
  let H := C*σ^(-r)
  have hH : 0 < H := mul_pos hC (Real.rpow_pos_of_pos hσ _)
  have hfa (y : X) : f o y ≤ ENNReal.ofReal H :=
    ENNReal.ofReal_le_ofReal
      (SubGaussianKernelBounds.uniform_upper p r dw c C hc.le hC.le hu σ hσ o y)
  have hbfin (t : ℝ) (ht : 0 < t) : M o one q t ≠ ⊤ :=
    ColoredProfileMoments.finite μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o one measurable_const 1 ENNReal.one_ne_top (ae_of_all μ (fun _ ↦ le_rfl))
      q hq t ht
  have hafin (t : ℝ) (ht : 0 < t) : M o (f o) q t ≠ ⊤ :=
    ColoredProfileMoments.finite μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o (f o) (ColoredHeatProfileSupermultiplicative.measurable_profile μ p heat dw c C o)
      (ENNReal.ofReal H) ENNReal.ofReal_ne_top (ae_of_all μ hfa) q hq t ht
  have hapos (t : ℝ) (ht : 0 < t) : 0 < a t := by
    have hp : 0 < p (t+σ) o o := (mul_pos (mul_pos hc (Real.rpow_pos_of_pos (add_pos ht hσ) _))
      (Real.exp_pos _)).trans_le (hl (t+σ) (add_pos ht hσ) o o)
    have hl := ColoredHeatProfileRate.lower_diagonal μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
      β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis o q hq t ht
    rw [← hActual] at hl
    have hh : 0 < ENNReal.ofReal (p (t+σ) o o)^q :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hp) ENNReal.ofReal_ne_top
    exact ENNReal.toReal_pos (hh.trans_le hl).ne' (hafin t ht)
  have hLo (t : ℝ) (ht : 0 < t) : (H^q)⁻¹*a t ≤ b t := by
    have h := ColoredProfileMoments.scale_mono μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
      (f o) one measurable_const (ENNReal.ofReal H)
      (ae_of_all μ (fun y ↦ by simpa only [mul_one] using hfa y)) o q hq0 t ht
    have ht' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top) (hbfin t ht)) h
    rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hH.le] at ht'
    change (H^q)⁻¹*(M o (f o) q t).toReal ≤ _
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hH _)).mpr (by simpa only [mul_comm] using ht')
  obtain ⟨R,T,hR,hT,hTail⟩ := ColoredFlatTailMoment.exists_tail μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  let C₀ : ℝ := 2^q*A*(CV*R^dh)^(q/2)
  let C₁ : ℝ := 2^q*T^q
  have hC₀ : 0 < C₀ := mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hA)
    (Real.rpow_pos_of_pos (mul_pos hCV (Real.rpow_pos_of_pos hR _)) _)
  have hC₁ : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hT _)
  have hUp (t : ℝ) (ht : 2 ≤ t) :
      b t ≤ C₀*t^(q*dh/2)*Real.sqrt (a (2*t-1))+C₁*Real.exp (-q*t) := by
    have ht0 : 0 < t := by linarith
    have ht1 : 0 < 2*t-1 := by linarith
    let S := Metric.ball o (R*t)
    have hS : MeasurableSet S := measurableSet_ball
    have hS0 : μ S ≠ 0 := ((ENNReal.ofReal_pos.mpr
      (mul_pos hcv (Real.rpow_pos_of_pos (mul_pos hR ht0) _))).trans_le
        (hLower o (R*t) (mul_pos hR ht0))).ne'
    have hSfin : μ S ≠ ⊤ := ((hUpper o (R*t) (mul_pos hR ht0)).trans_lt ENNReal.ofReal_lt_top).ne
    have hSpl := ColoredProfileMoments.flat_split μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
      S hS o q hq0 t ht0
    have hlM := hComp S hS hS0 hSfin t (by linarith)
    have hBall : M o (I S) q t ≤ ENNReal.ofReal A*
        (ENNReal.ofReal (CV*(R*t)^dh))^(q/2)*(M o (f o) q (2*t-1))^(1/2:ℝ) :=
      hlM.trans (mul_le_mul' (mul_le_mul' le_rfl
        (ENNReal.rpow_le_rpow (hUpper o (R*t) (mul_pos hR ht0)) (by positivity))) le_rfl)
    have hExt : M o (I Sᶜ) q t ≤ ENNReal.ofReal (T*Real.exp (-t))^q := by
      rw [ColoredProfileMoments.moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
        o (I Sᶜ) q t ht0]
      exact hTail t ht0 o
    let UBall := ENNReal.ofReal A*(ENNReal.ofReal (CV*(R*t)^dh))^(q/2)*(M o (f o) q (2*t-1))^(1/2:ℝ)
    let UTail := ENNReal.ofReal (T*Real.exp (-t))^q
    have hU : UBall ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hafin _ ht1))
    have hV : UTail ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top
    have hUV : (2:ℝ≥0∞)^q*(UBall+UTail) ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq0 (by norm_num)) (ENNReal.add_ne_top.mpr ⟨hU,hV⟩)
    have hh := ENNReal.toReal_mono hUV (hSpl.trans (mul_le_mul' le_rfl (add_le_add hBall hExt)))
    change b t ≤ ((2:ℝ≥0∞)^q*(UBall+UTail)).toReal at hh
    rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofNat,
      ENNReal.toReal_add hU hV] at hh
    have hUreal : UBall.toReal = A*(CV*R^dh)^(q/2)*t^(q*dh/2)*Real.sqrt (a (2*t-1)) := by
      simp only [UBall,ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hA.le,a]
      rw [ENNReal.toReal_ofReal (mul_pos hCV (Real.rpow_pos_of_pos (mul_pos hR ht0) _)).le,
        Real.mul_rpow hR.le ht0.le,← mul_assoc,
        Real.mul_rpow (mul_nonneg hCV.le (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg ht0.le _),
        ← Real.rpow_mul ht0.le,Real.sqrt_eq_rpow]
      rw [show dh*(q/2)=q*dh/2 by ring]
      ring
    have hVreal : UTail.toReal = T^q*Real.exp (-q*t) := by
      simp only [UTail,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (mul_pos hT (Real.exp_pos _)).le]
      rw [Real.mul_rpow hT.le (Real.exp_pos _).le,← Real.exp_mul]
      ring_nf
    rw [hUreal,hVreal] at hh
    simpa only [C₀,C₁,mul_add,mul_assoc] using hh
  refine ⟨ℓ,hℓ,hrate,?_⟩
  exact CompactToFlatRate.tendsto a b ℓ (H^q)⁻¹ C₀ C₁ (q*dh/2) q hℓ
    (inv_pos.mpr (Real.rpow_pos_of_pos hH _)) hC₀ hC₁ hq0
    ((eventually_gt_atTop (0 : ℝ)).mono (fun t ht ↦ hapos t ht)) hrate
    ((eventually_gt_atTop (0 : ℝ)).mono (fun t ht ↦ hLo t ht))
    ((eventually_ge_atTop (2 : ℝ)).mono (fun t ht ↦ hUp t ht))
end BCCK.ColoredFlatRate
