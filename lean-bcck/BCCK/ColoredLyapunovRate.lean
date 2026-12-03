module
public import BCCK.ColoredFlatRate
public import BCCK.ColoredRestrictedPair
public import BCCK.ColoredDiagonalProfile
public import BCCK.ColoredFlatPointComparison
public import BCCK.ColoredInitialRate

/-! # Existence and universality of the original colored Lyapunov exponents -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredLyapunovRate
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
local notation "M" => ColoredProfileMoments.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "f" => ColoredHeatProfileSupermultiplicative.profile p dw c C
local notation "one" => (fun _ : X ↦ (1 : ℝ≥0∞))
local notation "I" => fun S : Set X ↦ Set.indicator S one

include s hB hcont hlaw hadapt hsmp hstart hβ in
/-- The original restricted white moment is bounded by the reference heat-profile moment. -/
theorem restricted_comparison (q : ℝ) (hq : 1 ≤ q) :
    ∃ A : ℝ, 0 < A ∧ ∀ (o : X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ⊤ →
      ∀ t > (1/2:ℝ), M o (I S) q t ≤
        ENNReal.ofReal A*(μ S)^(q/2)*(M o (f o) q (2*t-1))^(1/2:ℝ) := by
  obtain ⟨k,hk,hkBound⟩ := ColoredDiagonalProfile.bound μ p heat s Q B hB hcont hlaw ℱ hadapt
    hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis q hq
  let A := ((ENNReal.ofReal k)^q)^(1/2:ℝ)
  have hq0 := zero_le_one.trans hq
  have hkh := ENNReal.rpow_ne_top_of_nonneg hq0 (ENNReal.ofReal_ne_top (r := k))
  have hA : 0 < A := ENNReal.rpow_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hk)
    ENNReal.ofReal_ne_top) hkh
  have hAfin : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hkh
  refine ⟨A.toReal,ENNReal.toReal_pos hA.ne' hAfin,?_⟩
  intro o S hS hS₀ hSfin t ht
  have ht0 : 0 < t := by linarith
  have hT : 0 < 2*t-1 := by linarith
  have hb := ColoredRestrictedPair.restricted_bound μ p heat s Q B hB hcont hlaw ℱ hadapt
    hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis S hS hS₀ hSfin t ht0 o q hq
  have hd := hkBound (2*t-1) hT o
  let J (z : {u : ℝ // 0 < u}) := ∫⁻ ω, K 0 z.1 le_rfl z.2 ((o,o),ω)^q ∂P
  have he : (⟨1+(2*t-1),by linarith⟩ : {u : ℝ // 0 < u}) = ⟨t+t,by linarith⟩ :=
    Subtype.ext (by ring)
  change J ⟨1+(2*t-1),by linarith⟩ ≤ _ at hd
  rw [he, ← ColoredProfileMoments.heat_profile_eq μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis o q (2*t-1)] at hd
  change (∫⁻ ω, K 0 (t+t) le_rfl (by linarith) ((o,o),ω)^q ∂P) ≤
    ENNReal.ofReal k ^ q * M o (f o) q (2*t-1) at hd
  rw [ColoredProfileMoments.moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis o (I S) q t ht0, ENNReal.ofReal_toReal hAfin]
  refine hb.trans ?_
  calc
    _ ≤ (μ S)^(q/2)*(ENNReal.ofReal k ^ q * M o (f o) q (2*t-1))^(1/2:ℝ) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hd (by norm_num))
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, mul_comm ((μ S)^(q/2)) A]

variable (dh CV cv : ℝ) (hCV : 0 < CV) (hcv : 0 < cv)
  (hLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cv*R^dh) ≤ μ (Metric.ball x R))
  (hUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))

include s hB hcont hlaw hadapt hsmp hstart hβ hCV hcv hLower hUpper in
/-- At every point the actual heat-profile and flat colored moments have the same rate. -/
theorem profiles_at (o : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      Tendsto (fun t ↦ Real.log (M o (f o) q t).toReal/t) atTop (𝓝 ℓ) ∧
      Tendsto (fun t ↦ Real.log (M o one q t).toReal/t) atTop (𝓝 ℓ) := by
  obtain ⟨A,hA,h⟩ := restricted_comparison μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp
    hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis q hq
  exact ColoredFlatRate.of_restricted μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis o q hq dh CV cv hCV hcv hLower hUpper A hA (h o)

include s hB hcont hlaw hadapt hsmp hstart hβ hCV hcv hLower hUpper in
/-- The original colored averaging family has one finite real-order moment rate for all
points and all nonzero nonnegative bounded initial classes. -/
theorem exists_rate (o : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ (x : X) (u₀ : X → ℝ) (_ : Measurable u₀) (_ : MemLp u₀ ⊤ μ),
      0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
      Tendsto (fun t ↦ Real.log (M x (fun y ↦ ENNReal.ofReal (u₀ y)) q t).toReal/t)
        atTop (𝓝 ℓ) := by
  have hprofiles := profiles_at μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart β r dw c C
    hdw hc hC γ hγ h2γr hD hβ hl hu D basis dh CV cv hCV hcv hLower hUpper
  obtain ⟨ℓ,hℓ,_,hFlat⟩ := hprofiles o q hq
  refine ⟨ℓ,hℓ,?_⟩
  intro x u₀ hu₀ hb h₀ hne
  obtain ⟨ℓ',_,hRef',hFlat'⟩ := hprofiles x q hq
  have he := ColoredFlatPointComparison.rate_eq μ p heat s Q B hB hcont hlaw ℱ hadapt
    hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis x o q hq ℓ' ℓ hFlat' hFlat
  rw [he] at hRef' hFlat'
  have h := ColoredInitialRate.of_profiles μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis x q hq ℓ hRef' hFlat' u₀ hu₀ hb h₀ hne
  exact h
end BCCK.ColoredLyapunovRate
