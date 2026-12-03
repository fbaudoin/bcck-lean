module

public import BCCK.SourceHeatKernelMass
public import BCCK.SourceHeatKernelProperties
public import BCCK.BoundedTests
public import BCCK.HeatTailDilation

/-! # Literal Chapman–Kolmogorov from the original L² operators -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace BCCK.SourceHeatKernelComposition

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [Measure.IsOpenPosMeasure μ]
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t^(-r) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (hm : ∀ t > 0, (fun x ↦ ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) =ᵐ[μ] fun _ ↦ 1)

local notation "env" => SourceHeatKernelMass.exists_envelope μ p hp r dw c C hdw hc hC hl hu hm
local notation "nn" => SourceHeatKernelMass.nonneg p r dw c C hc hl
local notation "mass" => SourceHeatKernelMass.mass μ p hp r dw c C hdw hc hC hl hu hm

include hp in
omit [Measure.IsOpenPosMeasure μ] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_slice (t : ℝ) (ht : 0 < t) : Continuous (Function.uncurry (p t)) := by
  convert PositiveTimeHeat.continuous_slice p hp t ht using 1
  exact funext (fun z ↦ (PositiveTimeHeat.zeroExtend_of_pos p ht z.1 z.2).symm)

include hc hC hl hu in
omit [Measure.IsOpenPosMeasure μ] [MeasurableSpace X] [BorelSpace X] in
theorem uniform_bound (t : ℝ) (ht : 0 < t) (x y : X) : ‖p t x y‖ ≤ C*t^(-r) := by
  rw [Real.norm_of_nonneg (nn t ht x y)]
  exact SubGaussianKernelBounds.uniform_upper p r dw c C hc.le hC.le hu t ht x y

omit [MetricSpace X] [BorelSpace X] [μ.IsOpenPosMeasure] in
private theorem square_integrable_of_bound {g : X → ℝ} (hi : Integrable g μ)
    (hg : ∀ y, 0 ≤ g y) (L : ℝ) (hb : ∀ y, g y ≤ L) :
    MemLp g 2 μ := by
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  refine (hi.const_mul L).mono' (hi.aestronglyMeasurable.pow 2) (ae_of_all μ (fun y ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hb y) (hg y)

include hp hdw hc hC hl hu hm in
theorem memLp_row (t : ℝ) (ht : 0 < t) (x : X) : MemLp (p t x) 2 μ := by
  have hi := HeatTailDilation.row_integrable p μ mass t ht x
  exact square_integrable_of_bound μ hi (nn t ht x) (C*t^(-r))
    (fun y ↦ (le_abs_self _).trans
      ((Real.norm_eq_abs _).trans_le (uniform_bound p r dw c C hc hC hl hu t ht x y)))

def row (t : ℝ) (ht : 0 < t) (x : X) : Lp ℝ 2 μ :=
  (memLp_row μ p hp r dw c C hdw hc hC hl hu hm t ht x).toLp (p t x)

local notation "R" => row μ p hp r dw c C hdw hc hC hl hu hm

include hp hdw hc hC hl hu hm in
theorem pairing (t : ℝ) (ht : 0 < t) (x : X) (f : Lp ℝ 2 μ) :
    inner ℝ (R t ht x) f = ∫ y, p t x y * f y ∂μ := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(memLp_row μ p hp r dw c C hdw hc hC hl hu hm t ht x).coeFn_toLp]
    with y hy
  exact congrArg (· * f y) hy

include hp hdw hc hC hl hu hm in
theorem continuous_average (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    Continuous (fun x ↦ ∫ y, p t x y * f y ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro o
  obtain ⟨g, hg, hnon, ⟨b, hb⟩, hbound⟩ := env t ht o
  have hq := square_integrable_of_bound μ hg hnon b hb
  apply tendsto_integral_filter_of_dominated_convergence (fun y ↦ g y * ‖f y‖)
  · exact Eventually.of_forall (fun x ↦
      (memLp_row μ p hp r dw c C hdw hc hC hl hu hm t ht x).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
  · filter_upwards [Metric.ball_mem_nhds o one_pos] with x hx
    exact ae_of_all μ (fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (nn t ht x y)]
      exact mul_le_mul_of_nonneg_right (hbound x hx y) (norm_nonneg _))
  · exact hq.integrable_mul (Lp.memLp f).norm
  · apply ae_of_all
    intro y
    have he : Continuous (fun x ↦ p t x y * f y) :=
      (((continuous_slice p hp t ht).comp
        (continuous_id.prodMk continuous_const)).mul continuous_const)
    exact he.continuousAt

variable (s : SourceHeatKernelProperties.SemigroupData μ p)

omit [MetricSpace X] [BorelSpace X] [μ.IsOpenPosMeasure] in
private theorem symmetric_operator (t : ℝ≥0) :
    (s.operator t).IsSymmetric := by
  let Q := SourceSemigroupKernelSymmetry.extend s.operator
  have hz : Q 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := by
    simpa only [Q, SourceSemigroupKernelSymmetry.extend, Real.toNNReal_zero] using s.zero
  have he := SemigroupGeneratorSymmetry.isSelfAdjoint Q
    (SourceSemigroupKernelSymmetry.extend_comp s.operator s.comp)
    s.generator s.graph (SourceSemigroupKernelSymmetry.continuous_extend s.operator s.continuous)
    hz s.selfadjoint t t.coe_nonneg
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  simpa only [Q, SourceSemigroupKernelSymmetry.extend_coe] using he

include hp hdw hc hC hl hu hm s in
/-- Composition of the original bounded heat operators gives an identity of
the actual heat rows for every starting point. -/
theorem row_comp (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) (x : X) :
    R (a + b : ℝ≥0) (NNReal.coe_pos.mpr (add_pos ha hb)) x =
      s.operator b (R a (NNReal.coe_pos.mpr ha) x) := by
  let u := R (a + b : ℝ≥0) (NNReal.coe_pos.mpr (add_pos ha hb)) x
  let v := R a (NNReal.coe_pos.mpr ha) x
  have he (f : Lp ℝ 2 μ) : inner ℝ u f = inner ℝ (s.operator b v) f := by
    let A := fun z ↦ ∫ y, p (a + b : ℝ≥0) z y * f y ∂μ
    let B := fun z ↦ ∫ y, p a z y * (s.operator b f) y ∂μ
    have hrep : s.operator a (s.operator b f) = s.operator (a+b) f :=
      congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ L f) (s.comp a b)
    have hab : A =ᵐ[μ] B :=
      (s.kernel (a+b) (add_pos ha hb) f).symm.trans
        ((by rw [hrep] : (s.operator (a+b) f : X → ℝ) =ᵐ[μ]
          (s.operator a (s.operator b f) : X → ℝ)).trans (s.kernel a ha _))
    have hep := congrFun (Measure.eq_of_ae_eq hab
      (continuous_average μ p hp r dw c C hdw hc hC hl hu hm _ (NNReal.coe_pos.mpr (add_pos ha hb)) f)
      (continuous_average μ p hp r dw c C hdw hc hC hl hu hm _ (NNReal.coe_pos.mpr ha) _)) x
    calc
      _ = A x := pairing μ p hp r dw c C hdw hc hC hl hu hm _ _ x f
      _ = B x := hep
      _ = inner ℝ v (s.operator b f) := (pairing μ p hp r dw c C hdw hc hC hl hu hm _ _ x _).symm
      _ = _ := (symmetric_operator μ p s b v f).symm
  have hh : inner ℝ (u - s.operator b v) (u - s.operator b v) = 0 := by
    rw [inner_sub_left, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

include hp hdw hc hC hl hu hm s in
/-- The original all-point Chapman–Kolmogorov identity follows before
constructing any diffusion law. -/
theorem chapman (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x) :
    ∀ a > 0, ∀ b > 0, ∀ x y,
      Integrable (fun z ↦ p a x z * p b z y) μ ∧
        (∫ z, p a x z * p b z y ∂μ) = p (a+b) x y := by
  apply HeatKernelPointwise.chapmanKolmogorov μ p (continuous_slice p hp)
    (HeatTailDilation.row_integrable p μ mass)
    (fun t ht ↦ ⟨C*t^(-r), uniform_bound p r dw c C hc hC hl hu t ht⟩)
  intro a ha b hb x
  let aₙ : ℝ≥0 := ⟨a, ha.le⟩
  let bₙ : ℝ≥0 := ⟨b, hb.le⟩
  have haₙ : 0 < aₙ := ha
  have hbₙ : 0 < bₙ := hb
  have hrow := row_comp μ p hp r dw c C hdw hc hC hl hu hm s aₙ bₙ haₙ hbₙ x
  have hrep₁ := (memLp_row μ p hp r dw c C hdw hc hC hl hu hm (a+b) (add_pos ha hb) x).coeFn_toLp
  have hrep₂ := (memLp_row μ p hp r dw c C hdw hc hC hl hu hm a ha x).coeFn_toLp
  filter_upwards [hrep₁, s.kernel bₙ hbₙ (R a ha x)] with y hy hb'
  have hv : s.operator bₙ (R a ha x) y = p (a+b) x y :=
    (congrArg (fun f : Lp ℝ 2 μ ↦ f y) hrow).symm.trans hy
  rw [← hv, hb']
  apply integral_congr_ae
  filter_upwards [hrep₂] with z hz
  change R a ha x z = p a x z at hz
  change p a x z * p b z y = p b y z * R a ha x z
  rw [hz, hsym b hb z y, mul_comm]

end BCCK.SourceHeatKernelComposition
