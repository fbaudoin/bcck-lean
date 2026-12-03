module
public import BCCK.ColoredEarlierHeatMoment
public import BCCK.ColoredProfileMoments
public import BCCK.HeatProfileSourceMinorization

/-! # Original bounded initial data reach the reference colored moment profile -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredInitialMomentComparison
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

local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C


local notation "Aug" => fun a t ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a t)) P


local notation "G" => ColoredExtendedIntervalKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "U" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (K a t ha ht) f
local notation "V" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (G a t ha ht) f
local notation "mX" => (inferInstance : MeasurableSpace X)





local notation "HP" => ColoredEarlierHeatMoment.heatProfile μ p
local notation "M" => ColoredProfileMoments.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "f" => ColoredHeatProfileSupermultiplicative.profile p dw c C

include heat in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
/-- Nonnegative measured initialization agrees with the literal real heat profile. -/
theorem heatProfile_ofReal (u₀ : X → ℝ) (hb : MemLp u₀ ⊤ μ)
    (h₀ : 0 ≤ᵐ[μ] u₀) (T : ℝ) (hT : 0 < T) (x : X) :
    HP T (fun y ↦ ENNReal.ofReal (u₀ y)) x = ENNReal.ofReal (HeatInitialProfile.value μ p u₀ T x) := by
  have hi := HeatInitialProfile.integrable μ p heat.mass u₀ hb T hT x
  have hn : ∀ᵐ y ∂μ, 0 ≤ p T x y*u₀ y :=
    h₀.mono (fun y hy ↦ mul_nonneg (heat.nonneg T hT x y) hy)
  rw [HeatInitialProfile.value,ite_eq_left hT,HeatSpatialSmoothing.average,
    ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr
  intro y
  exact (ENNReal.ofReal_mul (heat.nonneg T hT x y)).symm

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- Every original nonzero nonnegative bounded class dominates the reference moment after a fixed time. -/
theorem lower_shift (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ)
    (h₀ : 0 ≤ᵐ[μ] u₀) (hne : ¬ u₀ =ᵐ[μ] 0) (o : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ L > 1, ∃ c₁ : ℝ≥0∞, 0 < c₁ ∧ c₁ ≠ ⊤ ∧ ∀ t > 0,
      c₁*M o (f o) q t ≤ M o (fun y ↦ ENNReal.ofReal (u₀ y)) q (t+L) := by
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  obtain ⟨L,hL,a,ha,hmin⟩ := HeatProfileSourceMinorization.initial μ p r dw c C hdw hc hC hl hu
    heat.mass σ hσ o u₀ hb h₀ hne
  let F : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (u₀ y)
  have hF : Measurable F := hu₀.ennreal_ofReal
  have hq0 := zero_le_one.trans hq
  refine ⟨L,hL,ENNReal.ofReal a ^ q,ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ha) ENNReal.ofReal_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top,?_⟩
  intro t ht
  have hL0 := zero_lt_one.trans hL
  have hLt := lt_add_of_pos_left L ht
  let H := HP L F
  have hDom : ∀ y, ENNReal.ofReal a*f o y ≤ H y := by
    intro y
    rw [show H y = ENNReal.ofReal (HeatInitialProfile.value μ p u₀ L y) from
      heatProfile_ofReal μ p heat u₀ hb h₀ L hL0 y]
    change ENNReal.ofReal a * ENNReal.ofReal (p σ o y) ≤ _
    rw [← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_le_ofReal (hmin y)
  have hHM := ColoredEarlierHeatMoment.measurable_heatProfile μ p heat L F hF
  have hLower := ColoredEarlierHeatMoment.lower μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis 0 L (t+L) le_rfl hL0 hLt F hF o q hq
  rw [sub_zero] at hLower
  have hStat := ColoredKernelProfileOperatorLaw.stationary μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis L (t+L) hL0.le hLt o H hHM
  have hLaw := (hStat.comp (measurable_id.pow_const q : Measurable (fun x : ℝ≥0∞ ↦ x ^ q))).lintegral_eq
  simp only [Function.comp_apply,id_eq] at hLaw
  have ht' : 0 < t+L-L := sub_pos.mpr hLt
  have he : M o H q t = ∫⁻ ω, U L (t+L) hL0.le hLt H (o,ω)^q ∂P := by
    calc
      _ = M o H q (t+L-L) := by rw [add_sub_cancel_right]
      _ = ∫⁻ ω, U 0 (t+L-L) le_rfl ht' H (o,ω)^q ∂P :=
        ColoredProfileMoments.moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
          D basis o H q (t+L-L) ht'
      _ = _ := hLaw
  have hS := ColoredProfileMoments.scaled_lower μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    (f o) H (ColoredHeatProfileSupermultiplicative.measurable_profile μ p heat dw c C o)
    (ENNReal.ofReal a) (ae_of_all μ hDom) o q hq0 t ht
  have hEnd := ColoredProfileMoments.moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis o F q (t+L) (add_pos ht hL0)
  exact hS.trans (he.le.trans (hLower.trans_eq hEnd.symm))
end BCCK.ColoredInitialMomentComparison
