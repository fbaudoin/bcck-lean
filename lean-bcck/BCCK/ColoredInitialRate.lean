module
public import BCCK.ColoredInitialMomentComparison
public import BCCK.CompactToFlatRate

/-! # White fixed-order rates are independent of bounded nonzero initial data -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredInitialRate
open FundamentalWhiteJoint ColoredNonnegativeKernel

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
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

local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C
local notation "M" => ColoredProfileMoments.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "f" => ColoredHeatProfileSupermultiplicative.profile p dw c C
local notation "one" => (fun _ : X ↦ (1 : ℝ≥0∞))

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The actual colored bounded initial moment has the common reference and flat rate. -/
theorem of_profiles (o : X) (q : ℝ) (hq : 1 ≤ q) (ℓ : ℝ)
    (hReference : Tendsto (fun t ↦ Real.log (M o (f o) q t).toReal/t) atTop (𝓝 ℓ))
    (hFlat : Tendsto (fun t ↦ Real.log (M o one q t).toReal/t) atTop (𝓝 ℓ))
    (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ)
    (h₀ : 0 ≤ᵐ[μ] u₀) (hne : ¬ u₀ =ᵐ[μ] 0) :
    Tendsto (fun t ↦ Real.log (M o (fun y ↦ ENNReal.ofReal (u₀ y)) q t).toReal/t)
      atTop (𝓝 ℓ) := by
  let F : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (u₀ y)
  let N : ℝ := max 1 (lpNorm u₀ ⊤ μ)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hFN : ∀ᵐ y ∂μ, F y ≤ ENNReal.ofReal N := by
    filter_upwards [ae_le_lpNorm_exponent_top hb] with y hy
    exact ENNReal.ofReal_le_ofReal
      ((le_abs_self (u₀ y)).trans ((Real.norm_eq_abs (u₀ y) ▸ hy).trans (le_max_right _ _)))
  have hFM : Measurable F := hu₀.ennreal_ofReal
  have hq0 := zero_le_one.trans hq
  have hFinite := ColoredProfileMoments.finite μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o
  have hFinF := hFinite F hFM (ENNReal.ofReal N) ENNReal.ofReal_ne_top hFN q hq
  have hFinOne := hFinite one measurable_const 1 ENNReal.one_ne_top
    (ae_of_all μ (fun _ ↦ le_rfl)) q hq
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  have hbound (y : X) : f o y ≤ ENNReal.ofReal (C*σ^(-r)) :=
    ENNReal.ofReal_le_ofReal
      (SubGaussianKernelBounds.uniform_upper p r dw c C hc.le hC.le hu σ hσ o y)
  have hFinRef := hFinite (f o)
    (ColoredHeatProfileSupermultiplicative.measurable_profile μ p heat dw c C o)
    (ENNReal.ofReal (C*σ^(-r))) ENNReal.ofReal_ne_top (ae_of_all μ hbound) q hq
  let a (t : ℝ) := (M o (f o) q t).toReal
  let b (t : ℝ) := (M o one q t).toReal
  have ha (t : ℝ) (ht : 0 < t) : 0 < a t := by
    have hpp : 0 < p (t+σ) o o :=
      (mul_pos (mul_pos hc (Real.rpow_pos_of_pos (add_pos ht hσ) _)) (Real.exp_pos _)).trans_le
        (hl (t+σ) (add_pos ht hσ) o o)
    have h := ColoredHeatProfileRate.lower_diagonal μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
      β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis o q hq t ht
    rw [← ColoredProfileMoments.heat_profile_eq μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis o q t] at h
    exact ENNReal.toReal_pos ((ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpp)
      ENNReal.ofReal_ne_top).trans_le h).ne' (hFinRef t ht)
  have hBpos (t : ℝ) (ht : 0 < t) : 0 < b t :=
    ENNReal.toReal_pos (zero_lt_one.trans_le
      (ColoredProfileMoments.one_le_flat μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
        β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis o q hq t ht)).ne' (hFinOne t ht)
  obtain ⟨L,hL,A,hA,hAfin,hLo⟩ := ColoredInitialMomentComparison.lower_shift μ p heat s Q B hB hp
    hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis u₀ hu₀ hb h₀ hne o q hq
  have hAreal := ENNReal.toReal_pos hA.ne' hAfin
  let aL (t : ℝ) := a (t + -L)
  have haL (t : ℝ) (ht : L < t) : 0 < aL t := ha _ (by linarith)
  have hRateA := CompactToFlatRate.const_mul aL ℓ A.toReal hAreal
    ((eventually_gt_atTop L).mono haL) (CompactToFlatRate.translated a ℓ (-L) hReference)
  have hRateB := CompactToFlatRate.const_mul b ℓ (N^q) (Real.rpow_pos_of_pos hN _)
    ((eventually_gt_atTop 0).mono hBpos) hFlat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hRateA hRateB
  · filter_upwards [eventually_gt_atTop L] with t ht
    have ht0 : 0 < t := by linarith
    have htL : 0 < t + -L := by linarith
    have h := hLo (t + -L) htL
    rw [show t + -L + L = t by ring] at h
    have h' := ENNReal.toReal_mono (hFinF t ht0) h
    rw [ENNReal.toReal_mul] at h'
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hAreal (haL t ht)) h') ht0.le
  · filter_upwards [eventually_gt_atTop L] with t ht
    have ht0 : 0 < t := by linarith
    have htL : 0 < t + -L := by linarith
    have h := hLo (t + -L) htL
    rw [show t + -L + L = t by ring] at h
    have hLower := ENNReal.toReal_mono (hFinF t ht0) h
    rw [ENNReal.toReal_mul] at hLower
    have hP := (mul_pos hAreal (haL t ht)).trans_le hLower
    have hh := ColoredProfileMoments.scale_mono μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
      F one measurable_const (ENNReal.ofReal N)
      (hFN.mono (fun y hy ↦ by simpa only [mul_one] using hy)) o q hq0 t ht0
    have h' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top) (hFinOne t ht0)) hh
    rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hN.le] at h'
    exact div_le_div_of_nonneg_right (Real.log_le_log hP h') ht0.le
end BCCK.ColoredInitialRate
