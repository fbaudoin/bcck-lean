module
public import BCCK.ActualKernelConditional
public import BCCK.ColoredRawIntervalVersion
public import BCCK.ColoredKernelMoment

/-! The literal conditional means and conditional power inequalities on the original colored flow. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredSourceConditionalFlow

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
local notation "U" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (K a t ha ht) f
local notation "M" => fun a t ↦ D.supportedSigma (Ioo a t)
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C
local notation "HP" => fun T f x ↦ ∫⁻ y, ENNReal.ofReal (p T x y) * f y ∂μ
local notation "W" => fun (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (f : X → ℝ≥0∞)
    (k : X → ℝ≥0∞) ω ↦ ∫⁻ z, k z * U a b ha hab f (z,ω) ∂μ

include heat in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
private theorem heat_le_bound (f : X → ℝ≥0∞) (L : ℝ≥0∞) (hfL : ∀ᵐ z ∂μ, f z ≤ L)
    (T : ℝ) (hT : 0 < T) (x : X) : HP T f x ≤ L := by
  have hm : Measurable (p T x) :=
    heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hrow : Integrable (p T x) μ := by
    by_contra h
    have he := heat.mass T hT x
    rw [integral_undef h] at he
    exact zero_ne_one he
  have hmass : (∫⁻ y, ENNReal.ofReal (p T x y) ∂μ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hrow (ae_of_all μ (heat.nonneg T hT x)),
      heat.mass T hT x, ENNReal.ofReal_one]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (p T x y) * L ∂μ :=
      lintegral_mono_ae (hfL.mono (fun _ h ↦ mul_le_mul' le_rfl h))
    _ = L := by rw [lintegral_mul_const _ hm.ennreal_ofReal, hmass, one_mul]

private theorem finite_moment (q : ℝ) (hq : 1 ≤ q) (a t : ℝ) (ha : 0 ≤ a) (hat : a < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) (L : ℝ≥0∞) (hL : L ≠ ⊤) (hfL : ∀ᵐ z ∂μ, f z ≤ L)
    (x : X) : (∫⁻ ω, U a t ha hat f (x,ω)^q ∂P) ≠ ⊤ := by
  obtain ⟨A,E,_,_,h⟩ := ColoredKernelMoment.profile_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hpfin := ((heat_le_bound μ p heat f L hfL (σ*(t-a))
    (mul_pos hσ (sub_pos.mpr hat)) x).trans_lt hL.lt_top).ne
  exact ((h a t ha hat x f hf).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hq)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpfin))).ne

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The actual composed endpoint averages have the two source conditional means,
and conditional Jensen and smoothing on the original earlier raw interval. -/
theorem conditional (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧
      ∀ (a b t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbt : b < t)
        (f : X → ℝ≥0∞) (_ : Measurable f) (L : ℝ≥0∞) (_ : L ≠ ⊤) (_ : ∀ᵐ z ∂μ, f z ≤ L) (x : X),
      let Y := fun ω ↦ (U a t ha (hab.trans hbt) f (x,ω)).toReal
      let J := fun ω ↦ (W a b ha hab f (fun z ↦ ENNReal.ofReal (p (t-b) x z)) ω).toReal
      Integrable Y P ∧ Integrable (fun ω ↦ Y ω ^ q) P ∧
      (P[Y | M a b] =ᵐ[P] J) ∧
      (P[Y | M b t] =ᵐ[P]
        fun ω ↦ (U b t (ha.trans hab.le) hbt (HP (b-a) f) (x,ω)).toReal) ∧
      ((fun ω ↦ J ω ^ q) ≤ᵐ[P] P[fun ω ↦ Y ω ^ q | M a b]) ∧
      ((fun ω ↦ ENNReal.ofReal (P[fun ω ↦ Y ω ^ q | M a b] ω)) ≤ᵐ[P]
        fun ω ↦ (W a b ha hab f
          (fun z ↦ ENNReal.ofReal (A * Real.exp (E*(t-b)) * p (σ*(t-b)) x z)) ω)^q) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨A,E,hA,hE,hMom⟩ := ColoredKernelMoment.kernel_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  refine ⟨A,E,hA,hE,?_⟩
  intro a b t ha hab hbt f hf L hL hfL x
  have hb := ha.trans hab.le
  obtain ⟨G₀,hG₀,_,he₀⟩ := ColoredRawIntervalVersion.exists_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a b ha hab
  obtain ⟨G₁,hG₁,_,he₁⟩ := ColoredRawIntervalVersion.exists_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b t hb hbt
  have hi := OriginalIntervalIndependence.independent_supportedSigma D
    (A := Ioo a b) (B := Ioo b t) measurableSet_Ioo measurableSet_Ioo
    (disjoint_left.mpr (fun _ ha hb ↦ lt_asymm ha.2 hb.1))
  have hfinq := finite_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    q hq a t ha (hab.trans hbt) f hf L hL hfL x
  have hfin : (∫⁻ ω, U a t ha (hab.trans hbt) f (x,ω) ∂P) ≠ ⊤ := by
    simpa only [ENNReal.rpow_one] using (finite_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
      1 le_rfl a t ha (hab.trans hbt) f hf L hL hfL x)
  let k₀ := fun (z y : X) ↦ ENNReal.ofReal (p (b-a) z y)
  have hk₀ : Measurable (Function.uncurry k₀) :=
    (heat.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  let k₁ := fun z ↦ ENNReal.ofReal (p (t-b) x z)
  have hm₀ (z y : X) : (∫⁻ ω, G₀ ((z,y),ω) ∂P) = k₀ z y :=
    (lintegral_congr_ae (he₀ z y)).trans
      (ColoredNonnegativeKernel.mean_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b ha hab z y)
  have hm₁ (z : X) : (∫⁻ ω, G₁ ((x,z),ω) ∂P) = k₁ z :=
    (lintegral_congr_ae (he₁ x z)).trans
      (ColoredNonnegativeKernel.mean_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis b t hb hbt x z)
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  let T := σ*(t-b)
  have hT : 0 < T := mul_pos hσ (sub_pos.mpr hbt)
  let B₀ := fun z ↦ ENNReal.ofReal (A * Real.exp (E*(t-b)) * p T x z)
  have hB₀ : Measurable B₀ := (measurable_const.mul
    (heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).ennreal_ofReal
  have hpos (z : X) : 0 < p T x z :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hT _)) (Real.exp_pos _)).trans_le (hl T hT x z)
  have hBq (z : X) : (∫⁻ ω, G₁ ((x,z),ω)^q ∂P) ≤ B₀ z ^ q :=
    (lintegral_congr_ae ((he₁ x z).mono (fun _ h ↦ congrArg (· ^ q) h))).le.trans (hMom b t hb hbt x z)
  exact ActualKernelConditional.conditional μ P (D.supportedSigma_le (Ioo a b))
    (D.supportedSigma_le (Ioo b t)) hi (K a t ha (hab.trans hbt)) (K a b ha hab) (K b t hb hbt) G₀ G₁
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha (hab.trans hbt))
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a b ha hab)
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b t hb hbt)
    hG₀ hG₁ he₀ he₁ (ColoredNonnegativeKernel.compose_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b t ha hab hbt)
    f hf x k₀ hk₀ k₁ hm₀ hm₁ B₀ hB₀
    (fun z ↦ ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (mul_pos hA (Real.exp_pos _)) (hpos z)))
    (fun _ ↦ ENNReal.ofReal_ne_top) q hq hBq hfin hfinq

end BCCK.ColoredSourceConditionalFlow
