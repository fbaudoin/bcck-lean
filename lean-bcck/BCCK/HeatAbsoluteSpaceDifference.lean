module

public import BCCK.HeatAbsoluteTimeDifference
public import BCCK.HeatWeightedSpaceIncrement

/-! # Absolute spatial heat increments in the original Sobolev and inverse spaces -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.HeatAbsoluteSpaceDifference

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

/-- The literal absolute spatial difference before any quotient. -/
def value (t : ℝ) (x y z : X) : ℝ := |p t x z - p t y z|

include hp in
omit [SFinite μ] in
/-- Original joint kernel measurability gives actual absolute-difference measurability. -/
theorem measurable_value (t : ℝ) (x y : X) : Measurable (value p t x y) := by
  change Measurable (fun z ↦ |p t x z - p t y z|)
  simpa only [Real.norm_eq_abs, Function.comp_apply, Pi.sub_apply, id_eq] using
    ((hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
      (hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).norm

include hmass in
omit [SFinite μ] in
/-- The literal absolute spatial difference is genuinely in original L¹. -/
theorem integrable_value (t : ℝ) (ht : 0 < t) (x y : X) : Integrable (value p t x y) μ := by
  change Integrable (fun z ↦ |p t x z - p t y z|) μ
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    ((HeatL2Operator.integrable_kernel_row μ (p t) (hmass t ht) x).sub
      (HeatL2Operator.integrable_kernel_row μ (p t) (hmass t ht) y)).norm

include hp hn hu in
omit [SFinite μ] in
/-- It is also an actual original essentially bounded observable. -/
theorem memLp_top_value (t : ℝ) (ht : 0 < t) (x y : X) : MemLp (value p t x y) ∞ μ := by
  change MemLp (fun z ↦ |p t x z - p t y z|) ∞ μ
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    ((RieszHeatRows.memLp_top_row μ p hp hn r C hu t ht x).sub
      (RieszHeatRows.memLp_top_row μ p hp hn r C hu t ht y)).norm

include hn in
omit [MeasurableSpace X] [SFinite μ] in
/-- The literal absolute difference is dominated by the sum of its two positive endpoint rows. -/
theorem value_le (t : ℝ) (ht : 0 < t) (x y z : X) :
    value p t x y z ≤ p t x z + p t y z :=
  abs_sub_le_iff.mpr ⟨by linarith [hn t ht x z, hn t ht y z],
    by linarith [hn t ht x z, hn t ht y z]⟩

include hp hn hmass hsym hCK hu in
/-- Actual absolute spatial differences lie in the full original finite-energy Riesz class. -/
theorem mem_testSpace (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (t : ℝ) (ht : 0 < t) (x y : X) : value p t x y ∈ RieszSobolev.TestSpace μ γ p hp := by
  exact RieszBoundedTests.mem_testSpace μ p hp hn hmass r C hu γ hγ h2γr hsym hCK
    (measurable_value p hp t x y) (integrable_value μ p hmass t ht x y)
    (memLp_top_value μ p hp hn r C hu t ht x y)

/-- The literal absolute difference as its actual original admissible test. -/
def test (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (t : ℝ) (ht : 0 < t) (x y : X) : RieszSobolev.TestSpace μ γ p hp :=
  ⟨value p t x y, mem_testSpace μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x y⟩

/-- Its image in the same original covariance-null completion. -/
def element (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (t : ℝ) (ht : 0 < t) (x y : X) : RieszSobolev.Sobolev μ γ p hp :=
  RieszSobolev.embed μ γ p hp (test μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x y)

include hp hn hmass hsym hCK hu in
/-- Positive endpoint domination bounds the genuine absolute Sobolev norm without cancellation. -/
theorem norm_element_le_majorant (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (t : ℝ) (ht : 0 < t) (x y : X) (a D : ℝ) (ha : 0 < a) (hD : 0 ≤ D)
    (hbound : ∀ z, value p t x y z ≤ D * (p a x z + p a y z)) :
    ‖element μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x y‖ ≤
      D * (‖RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr a ha x‖ +
        ‖RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr a ha y‖) := by
  let fa := RieszHeatRows.testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr a ha x
  let fb := RieszHeatRows.testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr a ha y
  have hd := RieszPositiveDomination.norm_embed_le μ γ p hp
    (test μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x y) (D • (fa + fb))
    (fun z ↦ abs_nonneg _) hbound
  apply hd.trans
  rw [map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hD

include hp hsym hCK in
omit [SFinite μ] in
/-- The true white endpoint is the actual physical L² absolute-difference class. -/
theorem memLp_two_value (t : ℝ) (ht : 0 < t) (x y : X) : MemLp (value p t x y) 2 μ := by
  change MemLp (fun z ↦ |p t x z - p t y z|) 2 μ
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    ((HeatRows.memLp_row μ p hp hsym hCK t ht x).sub
      (HeatRows.memLp_row μ p hp hsym hCK t ht y)).norm

/-- The literal absolute spatial difference in original physical L². -/
def whiteVector (t : ℝ) (ht : 0 < t) (x y : X) : Lp ℝ 2 μ :=
  (memLp_two_value μ p hp hsym hCK t ht x y).toLp (value p t x y)

omit [SFinite μ] in
/-- The physical L² vector has the original absolute-difference representative a.e. -/
theorem whiteVector_ae (t : ℝ) (ht : 0 < t) (x y : X) :
    (whiteVector μ p hp hsym hCK t ht x y : X → ℝ) =ᵐ[μ] value p t x y := MemLp.coeFn_toLp _

include hp hn hsym hCK in
omit [SFinite μ] in
/-- The true zero-order norm obeys the same positive endpoint majorant. -/
theorem norm_whiteVector_le_majorant (t : ℝ) (ht : 0 < t) (x y : X)
    (a D : ℝ) (ha : 0 < a) (hD : 0 ≤ D)
    (hbound : ∀ z, value p t x y z ≤ D * (p a x z + p a y z)) :
    ‖whiteVector μ p hp hsym hCK t ht x y‖ ≤
      D * (‖HeatRows.row μ p hp hsym hCK a ha x‖ + ‖HeatRows.row μ p hp hsym hCK a ha y‖) := by
  let fa := HeatRows.row μ p hp hsym hCK a ha x
  let fb := HeatRows.row μ p hp hsym hCK a ha y
  have hdom : ‖whiteVector μ p hp hsym hCK t ht x y‖ ≤ ‖D • (fa + fb)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [whiteVector_ae μ p hp hsym hCK t ht x y,
      Lp.coeFn_smul D (fa + fb), Lp.coeFn_add fa fb,
      HeatRows.row_ae μ p hp hsym hCK a ha x,
      HeatRows.row_ae μ p hp hsym hCK a ha y] with z hz hsm hadd hfa hfb
    rw [hz, hsm, Pi.smul_apply, hadd, Pi.add_apply, hfa, hfb, smul_eq_mul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    change |(|p t x z - p t y z|)| ≤ |D * (p a x z + p a y z)|
    rw [abs_abs, abs_of_nonneg (mul_nonneg hD (add_nonneg (hn a ha x z) (hn a ha y z)))]
    exact hbound z
  apply hdom.trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hD


omit [MeasurableSpace X] [SFinite μ] in
/-- Exact scalar spatial scaling, also at zero distance. -/
theorem spatial_factor (D t e a dw : ℝ) (hD : 0 ≤ D) (ht : 0 < t) :
    (D / t ^ (1 / dw)) ^ a * t ^ e = D ^ a * t ^ (e - a / dw) := by
  have he : (t ^ (1 / dw * a))⁻¹ * t ^ e = t ^ (e - a / dw) := by
    rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1
    ring
  calc
    _ = D ^ a * ((t ^ (1 / dw * a))⁻¹ * t ^ e) := by
      rw [Real.div_rpow hD (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
      ring
    _ = _ := by rw [he]

omit [MeasurableSpace X] [SFinite μ] in
/-- A positive same-time two-row norm majorant gives the exact normalized spatial power. -/
theorem scale_majorant (v R₁ R₂ N K d D t e a dw : ℝ)
    (hK : 0 ≤ K) (hd : 0 < d) (hD : 0 ≤ D) (ht : 0 < t)
    (hv : v ≤ K * (D / t ^ (1 / dw)) ^ a * (R₁ + R₂))
    (hR₁ : R₁ ≤ N * (d * t) ^ e) (hR₂ : R₂ ≤ N * (d * t) ^ e) :
    v ≤ (2 * K * N * d ^ e) * D ^ a * t ^ (e - a / dw) := by
  calc
    _ ≤ K * (D / t ^ (1 / dw)) ^ a * (N * (d * t) ^ e + N * (d * t) ^ e) :=
      hv.trans (mul_le_mul_of_nonneg_left (add_le_add hR₁ hR₂)
        (mul_nonneg hK (Real.rpow_nonneg (div_nonneg hD (Real.rpow_nonneg ht.le _)) _)))
    _ = (2 * K * N * d ^ e) * ((D / t ^ (1 / dw)) ^ a * t ^ e) := by
      rw [Real.mul_rpow hd.le ht.le]
      ring
    _ = _ := by rw [spatial_factor D t e a dw hD ht]; ring

omit [MeasurableSpace X] [SFinite μ] in
/-- The literal squared spatial scaling follows from any positive norm coefficient. -/
theorem square_bound (v M D t a e : ℝ) (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (ht : 0 < t) (hb : v ≤ M * D ^ a * t ^ e) :
    v ^ 2 ≤ M ^ 2 * D ^ (2 * a) * t ^ (2 * e) := by
  have hDpow : (D ^ a) ^ 2 = D ^ (2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
    congr 1
    ring
  have htpow : (t ^ e) ^ 2 = t ^ (2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  simpa only [mul_pow, hDpow, htpow] using
    (sq_le_sq₀ hv (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hD _))
      (Real.rpow_nonneg ht.le _))).mpr hb

end BCCK.HeatAbsoluteSpaceDifference

namespace BCCK.SourceHeatAbsoluteSpaceDifference

/-- Spatial norm prefactor before choosing any metric space or heat kernel. -/
def normCoefficient (N e r dw q c C κ W θ : ℝ) : ℝ :=
  2*SourceHeatWeightedSpaceIncrement.coefficient r dw q c C κ W θ*N*
    (HeatKernelFractionalPower.dilation q c C θ)^e

theorem normCoefficient_pos (N e r dw q c C κ W θ : ℝ)
    (hN : 0 < N) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hW : 0 < W) (hθ : θ < 1) :
    0 < normCoefficient N e r dw q c C κ W θ := by
  have hK := SourceHeatWeightedSpaceIncrement.coefficient_pos r dw q c C κ W θ hc hC hW hθ
  have hd := HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ
  unfold normCoefficient
  exact mul_pos (mul_pos (mul_pos two_pos hK) hN) (Real.rpow_pos_of_pos (by linarith) e)

/-- Fixed squared spatial covariance bound in the positive-order branch. -/
def coefficient (γ r dw q c C κ W θ : ℝ) : ℝ :=
  (normCoefficient (RieszHeatRows.normConstant γ r C+1) (γ-r/2) r dw q c C κ W θ)^2

/-- Fixed squared spatial physical-L² bound in the white branch. -/
def whiteCoefficient (r dw q c C κ W θ : ℝ) : ℝ :=
  (normCoefficient (HeatAbsoluteTimeDifference.whiteRowCoefficient r C) (-r/2) r dw q c C κ W θ)^2

theorem coefficient_pos (γ r dw q c C κ W θ : ℝ)
    (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hW : 0 < W) (hθ : θ < 1) :
    0 < coefficient γ r dw q c C κ W θ :=
  sq_pos_of_pos (normCoefficient_pos _ _ r dw q c C κ W θ
    (by unfold RieszHeatRows.normConstant; positivity) hq hc hC hW hθ)

theorem whiteCoefficient_pos (r dw q c C κ W θ : ℝ)
    (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hW : 0 < W) (hθ : θ < 1) :
    0 < whiteCoefficient r dw q c C κ W θ :=
  sq_pos_of_pos (normCoefficient_pos _ _ r dw q c C κ W θ
    (HeatAbsoluteTimeDifference.whiteRowCoefficient_pos r C) hq hc hC hW hθ)


variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r dw q c C : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))

local notation "hu" => SourceHeatAbsoluteTimeDifference.uniform_upper p r dw q c C hc hC hupper
local notation "E" => HeatAbsoluteSpaceDifference.element μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu
local notation "V" => HeatAbsoluteSpaceDifference.whiteVector μ p k.measurable k.symmetric k.chapman

include k hq hc hC hlower hupper in
/-- Explicit original wBE gives genuine absolute spatial Sobolev norm scaling. -/
theorem norm_scaling_fixed (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (t : ℝ) (ht : 0 < t) (x y : X) :
      ‖E γ hγ h2γr t ht x y‖ ≤ normCoefficient (RieszHeatRows.normConstant γ r C+1) (γ-r/2) r dw q c C κ W θ * dist x y ^ (κ * θ) * t ^ (γ - r / 2 - κ * θ / dw) := by
  let K := SourceHeatWeightedSpaceIncrement.coefficient r dw q c C κ W θ
  have hK := SourceHeatWeightedSpaceIncrement.coefficient_pos r dw q c C κ W θ hc hC hW hθ1
  let d := HeatKernelFractionalPower.dilation q c C θ
  have hd := HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1
  have hweighted := SourceHeatWeightedSpaceIncrement.bound_fixed
    μ p k r dw q c C hq hc hC hlower hupper κ W hW hw θ hθ hθ1
  let N := RieszHeatRows.normConstant γ r C+1
  have hrow (a : ℝ) (ha : 0 < a) (x : X) :
      ‖RieszHeatRows.row μ p k.measurable k.nonneg k.mass k.symmetric k.chapman r C hu
        γ hγ h2γr a ha x‖ ≤ N*a^(γ-r/2) :=
    (RieszHeatRows.norm_row_le μ p k.measurable k.nonneg k.mass k.symmetric k.chapman r C hu
      γ hγ h2γr hC.le a ha x).trans
      (mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (Real.rpow_nonneg ha.le _))
  have hd0 : 0 < d := by linarith
  change _ ≤ (2*K*N*d^(γ-r/2)) * _ * _
  have hdt := mul_pos hd0 ht
  have hbound := HeatAbsoluteSpaceDifference.norm_element_le_majorant μ p k.measurable
    k.nonneg k.mass k.symmetric k.chapman r C hu γ hγ h2γr t ht x y (d * t)
    (K * (dist x y / t ^ (1 / dw)) ^ (κ * θ)) hdt (by positivity)
    (hweighted t ht x y)
  exact HeatAbsoluteSpaceDifference.scale_majorant _ _ _ N K d (dist x y) t
    (γ - r / 2) (κ * θ) dw hK.le hd0 dist_nonneg ht hbound
      (hrow (d * t) hdt x) (hrow (d * t) hdt y)

include k hq hc hC hlower hupper in
/-- Explicit original wBE gives genuine absolute spatial Sobolev norm scaling. -/
theorem norm_scaling (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, ∀ ht : 0 < t, ∀ x y,
      ‖E γ hγ h2γr t ht x y‖ ≤ M * dist x y ^ (κ * θ) * t ^ (γ - r / 2 - κ * θ / dw) :=
  ⟨normCoefficient (RieszHeatRows.normConstant γ r C+1) (γ-r/2) r dw q c C κ W θ,
    normCoefficient_pos _ _ r dw q c C κ W θ (by unfold RieszHeatRows.normConstant; positivity)
      hq hc hC hW hθ1,
    norm_scaling_fixed μ p k r dw q c C hq hc hC hlower hupper γ hγ h2γr κ W hW hw θ hθ hθ1⟩

include k hq hc hC hlower hupper in
/-- The literal positive-order exponent with a numerical squared prefactor. -/
theorem norm_sq_scaling_fixed (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (t : ℝ) (ht : 0 < t) (x y : X) :
    ‖E γ hγ h2γr t ht x y‖ ^ 2 ≤
      coefficient γ r dw q c C κ W θ * dist x y ^ (2*κ*θ) *
        t ^ (2*γ-r-2*κ*θ/dw) := by
  let M := normCoefficient (RieszHeatRows.normConstant γ r C+1) (γ-r/2)
    r dw q c C κ W θ
  have hM : 0 < M := normCoefficient_pos _ _ r dw q c C κ W θ
    (by unfold RieszHeatRows.normConstant; positivity) hq hc hC hW hθ1
  have h := norm_scaling_fixed μ p k r dw q c C hq hc hC hlower hupper
    γ hγ h2γr κ W hW hw θ hθ hθ1 t ht x y
  have hh := HeatAbsoluteSpaceDifference.square_bound _ M (dist x y) t _ _
    (norm_nonneg _) hM.le dist_nonneg ht h
  change _ ≤ M^2 * _ * _
  simpa only [show 2 * (κ * θ) = 2 * κ * θ by ring,
    show 2 * (γ - r / 2 - κ * θ / dw) = 2 * γ - r - 2 * κ * θ / dw by ring] using hh

include k hq hc hC hlower hupper in
/-- The literal positive-order squared exponent in source eq:W-space, for absolute differences. -/
theorem norm_sq_scaling (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, ∀ ht : 0 < t, ∀ x y,
      ‖E γ hγ h2γr t ht x y‖ ^ 2 ≤
        M * dist x y ^ (2 * κ * θ) * t ^ (2 * γ - r - 2 * κ * θ / dw) := by
  obtain ⟨M, hM, hb⟩ := norm_scaling μ p k r dw q c C hq hc hC hlower hupper
    γ hγ h2γr κ W hW hw θ hθ hθ1
  refine ⟨M ^ 2, sq_pos_of_pos hM, ?_⟩
  intro t ht x y
  have hh := HeatAbsoluteSpaceDifference.square_bound _ M (dist x y) t _ _
    (norm_nonneg _) hM.le dist_nonneg ht (hb t ht x y)
  simpa only [show 2 * (κ * θ) = 2 * κ * θ by ring,
    show 2 * (γ - r / 2 - κ * θ / dw) = 2 * γ - r - 2 * κ * θ / dw by ring] using hh

include k hq hc hC hlower hupper in
/-- The original physical L² identity has the separate order-zero absolute spatial estimate. -/
theorem white_norm_scaling_fixed (κ W : ℝ) (hW : 0 < W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (t : ℝ) (ht : 0 < t) (x y : X) :
      ‖V t ht x y‖ ≤ normCoefficient (HeatAbsoluteTimeDifference.whiteRowCoefficient r C) (-r/2) r dw q c C κ W θ * dist x y ^ (κ * θ) * t ^ (-r / 2 - κ * θ / dw) := by
  let K := SourceHeatWeightedSpaceIncrement.coefficient r dw q c C κ W θ
  have hK := SourceHeatWeightedSpaceIncrement.coefficient_pos r dw q c C κ W θ hc hC hW hθ1
  let d := HeatKernelFractionalPower.dilation q c C θ
  have hd := HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1
  have hweighted := SourceHeatWeightedSpaceIncrement.bound_fixed
    μ p k r dw q c C hq hc hC hlower hupper κ W hW hw θ hθ hθ1
  let N := HeatAbsoluteTimeDifference.whiteRowCoefficient r C
  have hrow (a : ℝ) (ha : 0 < a) (x : X) :
      ‖HeatRows.row μ p k.measurable k.symmetric k.chapman a ha x‖ ≤ N*a^(-r/2) := by
    simpa only [OriginalInverseReal.norm_ofReal, N, HeatAbsoluteTimeDifference.whiteRowCoefficient] using
      InverseHeatRows.identity_row_bound μ p k.measurable k.nonneg k.mass
        k.symmetric r C hu k.chapman a ha x
  have hd0 : 0 < d := by linarith
  change _ ≤ (2*K*N*d^(-r/2)) * _ * _
  have hdt := mul_pos hd0 ht
  have hbound := HeatAbsoluteSpaceDifference.norm_whiteVector_le_majorant μ p k.measurable
    k.nonneg k.symmetric k.chapman t ht x y (d * t)
    (K * (dist x y / t ^ (1 / dw)) ^ (κ * θ)) hdt (by positivity)
    (hweighted t ht x y)
  exact HeatAbsoluteSpaceDifference.scale_majorant _ _ _ N K d (dist x y) t
    (-r / 2) (κ * θ) dw hK.le hd0 dist_nonneg ht hbound
      (hrow (d * t) hdt x) (hrow (d * t) hdt y)

include k hq hc hC hlower hupper in
/-- The original physical L² identity has the separate order-zero absolute spatial estimate. -/
theorem white_norm_scaling (κ W : ℝ) (hW : 0 < W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, ∀ ht : 0 < t, ∀ x y,
      ‖V t ht x y‖ ≤ M * dist x y ^ (κ * θ) * t ^ (-r / 2 - κ * θ / dw) :=
  ⟨normCoefficient (HeatAbsoluteTimeDifference.whiteRowCoefficient r C) (-r/2) r dw q c C κ W θ,
    normCoefficient_pos _ _ r dw q c C κ W θ (HeatAbsoluteTimeDifference.whiteRowCoefficient_pos r C)
      hq hc hC hW hθ1,
    white_norm_scaling_fixed μ p k r dw q c C hq hc hC hlower hupper κ W hW hw θ hθ hθ1⟩

include k hq hc hC hlower hupper in
/-- The actual white integrand has the stated numerical squared prefactor. -/
theorem white_norm_sq_scaling_fixed (κ W : ℝ) (hW : 0 < W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (t : ℝ) (ht : 0 < t) (x y : X) :
    ‖V t ht x y‖ ^ 2 ≤
      whiteCoefficient r dw q c C κ W θ * dist x y ^ (2*κ*θ)*t ^ (-r-2*κ*θ/dw) := by
  let M := normCoefficient (HeatAbsoluteTimeDifference.whiteRowCoefficient r C) (-r/2)
    r dw q c C κ W θ
  have hM : 0 < M := normCoefficient_pos _ _ r dw q c C κ W θ
    (HeatAbsoluteTimeDifference.whiteRowCoefficient_pos r C) hq hc hC hW hθ1
  have h := white_norm_scaling_fixed μ p k r dw q c C hq hc hC hlower hupper
    κ W hW hw θ hθ hθ1 t ht x y
  have hh := HeatAbsoluteSpaceDifference.square_bound _ M (dist x y) t _ _
    (norm_nonneg _) hM.le dist_nonneg ht h
  change _ ≤ M^2 * _ * _
  simpa only [show 2 * (κ * θ) = 2 * κ * θ by ring,
    show 2 * (-r / 2 - κ * θ / dw) = -r - 2 * κ * θ / dw by ring] using hh

include k hq hc hC hlower hupper in
/-- The source squared zero-order exponent follows for the true physical L² absolute class. -/
theorem white_norm_sq_scaling (κ W : ℝ) (hW : 0 < W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, ∀ ht : 0 < t, ∀ x y,
      ‖V t ht x y‖ ^ 2 ≤ M * dist x y ^ (2 * κ * θ) * t ^ (-r - 2 * κ * θ / dw) := by
  obtain ⟨M, hM, hb⟩ := white_norm_scaling μ p k r dw q c C hq hc hC hlower hupper
    κ W hW hw θ hθ hθ1
  refine ⟨M ^ 2, sq_pos_of_pos hM, ?_⟩
  intro t ht x y
  have hh := HeatAbsoluteSpaceDifference.square_bound _ M (dist x y) t _ _
    (norm_nonneg _) hM.le dist_nonneg ht (hb t ht x y)
  simpa only [show 2 * (κ * θ) = 2 * κ * θ by ring,
    show 2 * (-r / 2 - κ * θ / dw) = -r - 2 * κ * θ / dw by ring] using hh


include k hq hc hC hlower hupper in
/-- The original spectral inverse has domain membership and the absolute spatial bound. -/
theorem inverse_norm_sq_scaling (s : SourceHeatKernelProperties.SemigroupData μ p)
    (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, ∀ ht : 0 < t, ∀ x y,
      ∃ hd : HeatResolventComplexification.ofReal μ (V t ht x y) ∈
        (SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ).domain,
      ‖SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ
        ⟨HeatResolventComplexification.ofReal μ (V t ht x y), hd⟩‖ ^ 2 ≤
        M * dist x y ^ (2 * κ * θ) * t ^ (2 * γ - r - 2 * κ * θ / dw) := by
  obtain ⟨M, hM, hb⟩ := norm_sq_scaling μ p k r dw q c C hq hc hC hlower hupper
    γ hγ h2γr κ W hW hw θ hθ hθ1
  refine ⟨M, hM, ?_⟩
  intro t ht x y
  dsimp only [SourceRieszSpectralAgreement.inverse, SpectralCutoffDomain.partialInverse]
  let hc0 := SourceHeatGeneratorIdentification.orbitContinuous μ p
    k.measurable k.nonneg k.mass k.symmetric r C hu s
  let f := HeatAbsoluteSpaceDifference.value p t x y
  have hfm : Measurable f := HeatAbsoluteSpaceDifference.measurable_value p k.measurable t x y
  have hfi : Integrable f μ := HeatAbsoluteSpaceDifference.integrable_value μ p k.mass t ht x y
  have hfb : MemLp f ∞ μ := HeatAbsoluteSpaceDifference.memLp_top_value μ p k.measurable
    k.nonneg r C hu t ht x y
  have heVec : RieszOriginalInverseTests.vector μ f hfi hfb = V t ht x y := by
    apply Lp.ext
    exact (RieszOriginalInverseTests.vector_ae μ f hfi hfb).trans
      (HeatAbsoluteSpaceDifference.whiteVector_ae μ p k.measurable k.symmetric
        k.chapman t ht x y).symm
  have hi := RieszOriginalInverseTests.inverse_eq_transform μ p k.measurable k.nonneg k.mass
    k.symmetric r C hu hc0 k.chapman γ hγ (by linarith) f hfm hfi hfb
  simp only [heVec] at hi
  obtain ⟨hd, heq⟩ := hi
  refine ⟨hd, ?_⟩
  change ‖SpectralCutoffDomain.inverse μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc0 k.chapman γ hγ _‖ ^ 2 ≤ _
  rw [heq, OriginalInverseReal.norm_ofReal]
  have htst : RieszOriginalInverseTests.test μ p k.measurable k.nonneg k.mass k.symmetric
      r C hu k.chapman γ hγ (by linarith) f hfm hfi hfb =
        HeatAbsoluteSpaceDifference.test μ p k.measurable k.nonneg k.mass k.symmetric
          k.chapman r C hu γ hγ h2γr t ht x y := Subtype.ext rfl
  rw [htst, ← RieszSobolev.realization_embed,
    (RieszSobolev.realization μ γ p k.measurable).norm_map]
  exact hb t ht x y

end BCCK.SourceHeatAbsoluteSpaceDifference
