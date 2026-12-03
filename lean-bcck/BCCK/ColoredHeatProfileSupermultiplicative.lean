module
public import BCCK.ColoredThreeIntervalLower
public import BCCK.ColoredKernelProfileOperatorLaw
public import BCCK.HeatProfileMinorization

/-! # The genuine shift-supermultiplicative colored heat-profile moments -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredHeatProfileSupermultiplicative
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




/-- The literal heat-profile data of the original Lyapunov argument. -/
def profile (o : X) (y : X) : ℝ≥0∞ := ENNReal.ofReal (p σ o y)
local notation "f" => profile p dw c C

include heat in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
theorem measurable_profile (o : X) : Measurable (f o) :=
  (heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal

/-- Actual nonnegative moments of the chosen heat-profile solution on the original space. -/
def moment (o : X) (q t : ℝ) : ℝ≥0∞ :=
  if ht : 0 < t then ∫⁻ ω, U 0 t le_rfl ht (f o) (o,ω) ^ q ∂P else 0
local notation "m" => moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

theorem moment_posTime (o : X) (q t : ℝ) (ht : 0 < t) :
    m o q t = ∫⁻ ω, U 0 t le_rfl ht (f o) (o,ω) ^ q ∂P := dite_eq_left ht

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The exact original colored heat-profile moment satisfies the shifted source inequality. -/
theorem exists_shift (o : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ L : ℝ, 1 < L ∧ ∃ k : ℝ≥0∞, 0 < k ∧ k ≠ ⊤ ∧
      ∀ a b : ℝ, 1 < a → 1 < b → k*m o q a*m o q b ≤ m o q (a+b+L-1) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hSigma : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  have he : 1 ≤ dw*(1/(dw-1)) := by
    have h0 : 0 < dw-1 := sub_pos.mpr hdw
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀ h0).mpr (by linarith)
  obtain ⟨L,hL,l,hl0,hRank⟩ := HeatProfileMinorization.exists_product_minorization p r dw
    (1/(dw-1)) c C (by positivity) he hc hC hl hu σ hSigma o
  obtain ⟨A,E,hA,hE,hSmooth⟩ := ColoredTwoIntervalMoments.upper μ p heat s Q B hB hp hlaw
    ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis q hq
  let b₀ := ENNReal.ofReal (A*Real.exp E)
  let c₀ := ENNReal.ofReal l
  have hb0 : 0 < b₀ := ENNReal.ofReal_pos.mpr (mul_pos hA (Real.exp_pos _))
  have hbt : b₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc0 : 0 < c₀ := ENNReal.ofReal_pos.mpr hl0
  have hct : c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq0 := zero_le_one.trans hq
  have hbq : 0 < b₀^q := ENNReal.rpow_pos hb0 hbt
  have hbqt : b₀^q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0 hbt
  let k := c₀^q*(b₀^q)⁻¹
  have hk0 : 0 < k := pos_iff_ne_zero.mpr
    (mul_ne_zero (ENNReal.rpow_pos hc0 hct).ne' (ENNReal.inv_pos.mpr hbqt).ne')
  have hkt : k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0 hct)
    (ENNReal.inv_ne_top.mpr hbq.ne')
  refine ⟨L,hL,k,hk0,hkt,?_⟩
  intro a b ha hb
  have ha0 := zero_lt_one.trans ha
  have hb0' := zero_lt_one.trans hb
  let a₁ := a-1
  let a₂ := a₁+L
  let t := a₂+b
  have ha₁ : 0 < a₁ := sub_pos.mpr ha
  have ha₂ : a₁ < a₂ := lt_add_of_pos_right _ (zero_lt_one.trans hL)
  have hat : a₂ < t := lt_add_of_pos_right _ hb0'
  have ha₁a : a₁ < a := sub_lt_self _ zero_lt_one
  have htDur : a-a₁ = 1 := by dsimp only [a₁]; ring
  have hmidDur : a₂-a₁ = L := by dsimp only [a₂]; ring
  have hendDur : t-a₂ = b := by dsimp only [t]; ring
  have htim : t = a+b+L-1 := by dsimp only [t,a₂,a₁]; ring
  have h0t : 0 < t := ((ha₁.trans ha₂).trans hat)
  have hfm := measurable_profile μ p heat dw c C o
  have hRank' : ∀ x y, c₀*f o x*f o y ≤ ENNReal.ofReal (p (a₂-a₁) x y) := by
    intro x y
    rw [hmidDur,show c₀ = ENNReal.ofReal l from rfl]
    rw [profile,profile,← ENNReal.ofReal_mul hl0.le,
      ← ENNReal.ofReal_mul (mul_nonneg hl0.le (heat.nonneg σ hSigma o x))]
    exact ENNReal.ofReal_le_ofReal (hRank x y)
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, f o y*U 0 a₁ le_rfl ha₁ (f o) (y,ω) ∂μ
  have hF : Measurable F := by
    have hu' := NonnegativeKernelOperator.measurable_apply μ _
      (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis 0 a₁ le_rfl ha₁) (f o) hfm
    have h' : Measurable (fun z : Ω × X ↦ f o z.2*U 0 a₁ le_rfl ha₁ (f o) (z.2,z.1)) :=
      (hfm.comp measurable_snd).mul (hu'.comp measurable_swap)
    exact h'.lintegral_prod_right'
  have hS := hSmooth 0 a₁ a le_rfl ha₁ ha₁a (f o) hfm o
  rw [htDur,mul_one,mul_one] at hS
  have hSm : m o q a ≤ b₀^q * ∫⁻ ω, F ω ^ q ∂P := by
    rw [moment_posTime μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o q a ha0]
    refine hS.trans_eq ?_
    change (∫⁻ ω, (b₀ * F ω)^q ∂P) = _
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
    exact lintegral_const_mul _ (hF.pow_const _)
  have hB := ColoredThreeIntervalLower.comparison μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis 0 a₁ a₂ t le_rfl ha₁ ha₂ hat
    (f o) (f o) hfm hfm o c₀ hRank' q hq
  have hStat := ColoredKernelProfileOperatorLaw.stationary μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a₂ t (ha₁.trans ha₂).le hat o (f o) hfm
  have hLaw := (hStat.comp (measurable_id.pow_const q : Measurable (fun x : ℝ≥0∞ ↦ x ^ q))).lintegral_eq
  simp only [Function.comp_apply,id_eq] at hLaw
  rw [← hLaw] at hB
  have heTime : (∫⁻ ω, U 0 (t-a₂) le_rfl (sub_pos.mpr hat) (f o) (o,ω)^q ∂P) = m o q b := by
    rw [← moment_posTime μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o q (t-a₂)
      (sub_pos.mpr hat),hendDur]
  rw [heTime,← moment_posTime μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o q t h0t] at hB
  have hh : c₀^q*m o q b*m o q a ≤ b₀^q*m o q t := calc
    _ ≤ (c₀^q*m o q b)*(b₀^q*∫⁻ ω, F ω ^ q ∂P) := mul_le_mul' le_rfl hSm
    _ = b₀^q*(c₀^q*m o q b*∫⁻ ω, F ω ^ q ∂P) := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl hB
  have H := mul_le_mul' (le_refl ((b₀^q)⁻¹)) hh
  change _ ≤ m o q (a+b+L-1)
  rw [← htim]
  calc
    _ = _ := by dsimp only [k]; ac_rfl
    _ ≤ (b₀^q)⁻¹ * (b₀^q*m o q t) := H
    _ = _ := by rw [← mul_assoc,ENNReal.inv_mul_cancel hbq.ne' hbqt,one_mul]

end BCCK.ColoredHeatProfileSupermultiplicative
