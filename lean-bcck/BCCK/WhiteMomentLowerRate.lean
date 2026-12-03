module
public import BCCK.WhiteFiniteBallLower
public import BCCK.BallTestingOptimization
public import BCCK.MomentRateFromNorm

/-! # The actual white Lyapunov rate has the exact source quantitative lower scaling -/

@[expose] public section
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteMomentLowerRate

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t ↦ B t ω))
  (hstart : ∀ x, ∀ᵐ ω ∂P x, B 0 ω = x)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc₀ : 0 < c) (hC : 0 < C)
  (hr₀ : 0 ≤ r) (hr : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (dh cV CV : ℝ) (hcV : 0 < cV) (hCV : 0 < CV) (hdim : dw*r=dh)
  (hvolL : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cV*R^dh) ≤ μ (Metric.ball x R))
  (hvolU : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "one" => (fun _ : X ↦ (1:ℝ))

variable (hAdm : Parameters.Admissible dh dw 0)

include s hB hp hlaw hadapt hsmp hc hstart hdw hc₀ hC hr₀ hr hl hu hcV hCV hdim hvolL hvolU hAdm in
/-- The exact quantitative lower bound for the actual common rate of original flat
white mild solutions. The single structural constant precedes β and every real q>1. -/
theorem lower :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β > 0,
      ∀ (v : WhiteMildCompetitor.Solution μ p k.measurable D basis one β),
      ∀ q > 1, ∀ (x : X) (ℓ : ℝ),
      Tendsto (fun t : ℝ ↦ Real.log (∫ ω, v.value ((t.toNNReal,x),ω)^q ∂ν)/t)
        atTop (𝓝 ℓ) →
      κ*q*(β^2*(q-1))^(dw/(dw-dh)) ≤ ℓ := by
  obtain ⟨δ,Cexit,hδ,_,hE,hBall⟩ := WhiteFiniteBallLower.bound μ p k s P B hB hp hlaw ℱ hadapt
    hsmp hc hstart r dw c C hdw hc₀ hC hr₀ hr hl hu dh cV CV hcV hCV hdim hvolL hvolU D basis
  let M := max Cexit CV
  have hM : 0 < M := hE.trans_le (le_max_left _ _)
  obtain ⟨κ,hκ,hOptimize⟩ := BallTestingOptimization.lower_of_all_tests 1 M dh dw 0
    one_pos hM (zero_lt_one.trans hdw) hAdm
  refine ⟨κ,hκ,?_⟩
  intro β hβ v q hq x ℓ hRate
  have hq0 := zero_lt_one.trans hq
  have qNorm : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have qFin : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : MemLp one ⊤ μ :=
    memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le))
  have hu₁ := SubGaussianKernelBounds.uniform_upper p r dw c C hc₀.le hC.le hu
  have hZ (T : ℝ≥0) (hT : 0 < T) : 0 ≤ᵐ[ν] fun ω ↦ v.value ((T,x),ω) :=
    WhiteWickNonneg.solution_ae_nonneg μ p k s P B hB hp hlaw ℱ hadapt hsmp
      r C hu₁ hr hC.le β one measurable_const hb (ae_of_all μ (fun _ ↦ zero_le_one))
      D basis T hT x (hstart x) v
  have hNorm (T : ℝ≥0) (hT : 0 < T) :
      lpNorm (fun ω ↦ v.value ((T,x),ω)) (ENNReal.ofReal q) ν =
        (∫ ω, v.value ((T,x),ω)^q ∂ν)^(1/q) := by
    have hm : Measurable (fun ω ↦ v.value ((T,x),ω)) :=
      v.measurable.comp (measurable_const.prodMk measurable_id)
    rw [lpNorm_eq_integral_norm_rpow_toReal qNorm qFin hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le,one_div]
    congr 1
    apply integral_congr_ae
    filter_upwards [hZ T hT] with ω hω
    rw [Real.norm_of_nonneg hω]
  have hObj (R : ℝ) (hR : 0 < R) (η : ℝ) (hη : 0 < η) :
      q*(BallTestingOptimization.gaussianValue 1 M β q dh (2*(0:ℝ)*dw) R η-M*R^(-dw)) ≤ ℓ := by
    let a := BallTestingOptimization.gaussianValue 1 M β q dh (2*(0:ℝ)*dw) R η-M*R^(-dw)
    have ha : a ≤ β*η-Cexit/R^dw-CV*η^2*R^dh/(2*(q-1)) := by
      have h1 : Cexit/R^dw ≤ M/R^dw :=
        div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _)
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right Cexit CV)
          (sq_nonneg η)) (Real.rpow_nonneg hR.le dh)) (by linarith : 0 ≤ 2*(q-1))
      dsimp only [a,BallTestingOptimization.gaussianValue]
      simp only [mul_zero,zero_mul,Real.rpow_zero,one_mul,mul_one,add_zero,Real.rpow_neg hR.le,
        ← div_eq_mul_inv]
      linarith
    have h := MomentRateFromNorm.lower (fun t : ℝ ↦ ∫ ω, v.value ((t.toNNReal,x),ω)^q ∂ν)
       q ℓ δ a hq0 hδ ?_ ?_ hRate
    · exact h
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact integral_nonneg_of_ae ((hZ t.toNNReal (Real.toNNReal_pos.mpr ht)).mono
        (fun _ he ↦ Real.rpow_nonneg he q))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have ht' := Real.toNNReal_pos.mpr ht
      rw [← hNorm t.toNNReal ht']
      have hb' := hBall β hβ v q hq x R hR η hη t.toNNReal ht'
      rw [Real.coe_toNNReal t ht.le] at hb'
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha ht.le)) hδ.le).trans hb'
  simpa only [mul_zero,zero_mul,add_zero,one_mul] using hOptimize β hβ q hq ℓ hObj
end BCCK.WhiteMomentLowerRate
