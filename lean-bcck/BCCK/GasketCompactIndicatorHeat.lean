module

public import BCCK.GasketCompactHeatExchange
public import BCCK.GasketBoundedHeatGenerator
public import BCCK.HeatSpatialSmoothing
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The canonical heat pairing of the literal compact indicator -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCompactIndicatorHeat
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketSpatialCovers
open GasketCompactBoundaryDistance GasketCanonicalHeat
open GasketBoundedHeatGenerator GasketCompactHeatExchange

local notation "K" => embeddedCompact
local notation "ν" => normalized
local notation "H" => Lp ℝ 2 ν
local notation "p" => GasketCanonicalHeat.kernel
local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "T" => GasketHeatKernel.Semigroup.operator GasketCanonicalSemigroup.semigroup
local instance : SigmaFinite normalized := sigmaFinite

def indicator : Space → ℝ := (K).indicator (fun _ ↦ (1:ℝ))

theorem indicator_measurable : Measurable indicator := measurable_const.indicator measurable_embedded

theorem indicator_norm_le (x : Space) : ‖indicator x‖ ≤ 1 := by
  by_cases h : x ∈ K
  · rw [indicator,indicator_of_mem h,norm_one]
  · rw [indicator,indicator_of_notMem h,norm_zero]
    exact zero_le_one

theorem indicator_memLp_top : MemLp indicator ∞ ν :=
  memLp_top_of_bound indicator_measurable.aestronglyMeasurable 1
    (Eventually.of_forall indicator_norm_le)

def test : H := indicatorConstLp 2 measurable_embedded
  (by rw [compact_mass]; exact ENNReal.one_ne_top) 1

theorem test_ae : (test : Space → ℝ) =ᵐ[ν] indicator := indicatorConstLp_coeFn

theorem inner_test (u : H) (g : Space → ℝ) (h : (u : Space → ℝ) =ᵐ[ν] g) :
    inner ℝ test u = ∫ x in K, g x ∂ν := by
  rw [PAM.L2Pairing.inner_eq_integral_mul,← integral_indicator measurable_embedded]
  apply integral_congr_ae
  filter_upwards [test_ae,h] with x hf hu
  rw [hf,hu]
  by_cases hx : x ∈ K
  · rw [indicator,indicator_of_mem hx,indicator_of_mem hx,one_mul]
  · rw [indicator,indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]

def profile (t : ℝ) : Space → ℝ := HeatSpatialSmoothing.average ν p t indicator

theorem profile_eq_setIntegral (t : ℝ) (x : Space) :
    profile t x = ∫ y in K, p t x y ∂ν := by
  rw [← integral_indicator measurable_embedded]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change p t x y*indicator y = (K).indicator (p t x) y
  by_cases hy : y ∈ K
  · rw [indicator,indicator_of_mem hy,indicator_of_mem hy,mul_one]
  · rw [indicator,indicator_of_notMem hy,indicator_of_notMem hy,mul_zero]

theorem profile_measurable (t : ℝ) : Measurable (profile t) := by
  have hp : Measurable (fun z : Space × Space ↦ p t z.1 z.2) :=
    measurable_kernel.comp (measurable_const.prodMk measurable_id)
  exact (hp.mul (indicator_measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem profile_nonnegative (t : ℝ) (ht : 0 < t) (x : Space) : 0 ≤ profile t x := by
  rw [profile_eq_setIntegral]
  exact integral_nonneg (nonnegative_kernel t ht x)

theorem profile_norm_le (t : ℝ) (ht : 0 < t) (x : Space) : ‖profile t x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (profile_nonnegative t ht x),profile_eq_setIntegral]
  exact (setIntegral_le_integral (integrable_row t ht x)
    (Eventually.of_forall (nonnegative_kernel t ht x))).trans_eq (integral_one t ht x)

theorem profile_ae (t : ℝ) (ht : 0 < t) : (T t.toNNReal test : Space → ℝ) =ᵐ[ν] profile t := by
  apply (GasketHeatKernel.operator_ae S t ht test).trans
  apply Eventually.of_forall
  intro x
  apply integral_congr_ae
  filter_upwards [test_ae] with y hy
  rw [hy]

def overlap (t : ℝ) : ℝ := inner ℝ test (T t.toNNReal test)

theorem overlap_continuous : Continuous overlap :=
  (innerSL ℝ test).continuous.comp (((S).continuous_orbit test).comp continuous_real_toNNReal)

theorem overlap_differentiableAt (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ overlap t := by
  obtain ⟨u,hu,_⟩ := strong_derivative_graph t ht test
  exact ((innerSL ℝ test).hasFDerivAt.comp_hasDerivAt t hu).differentiableAt

theorem overlap_zero : overlap 0 = 1 := by
  unfold overlap
  rw [Real.toNNReal_zero,(S).zero,ContinuousLinearMap.id_apply,inner_test test indicator test_ae]
  have hEq : (∫ x in K, indicator x ∂ν) = ∫ _x in K, (1:ℝ) ∂ν :=
    setIntegral_congr_fun measurable_embedded (fun x hx ↦ indicator_of_mem hx _)
  rw [hEq, setIntegral_const, Measure.real, compact_mass, ENNReal.toReal_one, one_smul]

theorem overlap_as_integral (t : ℝ) (ht : 0 < t) :
    overlap t = ∫ x in K, profile t x ∂ν :=
  inner_test _ _ (profile_ae t ht)

theorem overlap_vanishes : Tendsto overlap atTop (𝓝 0) := by
  obtain ⟨C,hC,hU⟩ := uniform_upper_bound
  have hr : 0 < hausdorff/walk := div_pos positive_hausdorff positive_walk
  have h0 := (tendsto_rpow_neg_atTop hr).const_mul C
  have h0' : Tendsto (fun t : ℝ ↦ C*t^(-(hausdorff/walk))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h0
  apply squeeze_zero' _ _ h0'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [overlap_as_integral t ht]
    exact integral_nonneg (profile_nonnegative t ht)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [overlap_as_integral t ht]
    have hvol : (ν).real K = 1 := by rw [Measure.real,compact_mass,ENNReal.toReal_one]
    let c := C*t^(-(hausdorff/walk))
    have hi : IntegrableOn (fun _ : Space ↦ c) K ν :=
      integrableOn_const (by rw [compact_mass]; exact ENNReal.one_ne_top)
    have hpoint (x : Space) : profile t x ≤ c := by
      rw [profile_eq_setIntegral]
      have h := integral_mono (integrable_row t ht x).integrableOn hi
        (fun y ↦ by simpa only [neg_div] using hU t ht x y)
      simpa only [setIntegral_const,hvol,one_smul] using h
    have hm : IntegrableOn (profile t) K ν := by
      apply hi.mono' (profile_measurable t).aestronglyMeasurable
      exact Eventually.of_forall (fun x ↦ by
        rw [Real.norm_of_nonneg (profile_nonnegative t ht x)]
        exact hpoint x)
    simpa only [setIntegral_const,hvol,one_smul] using integral_mono hm hi hpoint

theorem overlap_crossing_bound (s : ℝ) (hs : 0 < s) (t : ℝ≥0) (ht : 0 < t)
    (κ D : ℝ) (hκ : 0 < κ) (hD : 0 ≤ D)
    (hb : ∀ x y, |profile s x-profile s y| ≤ D*(dist x y)^κ) :
    ENNReal.ofReal |overlap s - overlap (s+(t:ℝ))| ≤
      ENNReal.ofReal D * GasketCompactCrossingPower.crossing κ t := by
  let u := T s.toNNReal test
  let g := profile s
  have hu : (u : Space → ℝ) =ᵐ[ν] g := profile_ae s hs
  have he : T t u = T (s+(t:ℝ)).toNNReal test := by
    have ha : (s+(t:ℝ)).toNNReal = t+s.toNNReal := by
      rw [Real.toNNReal_add hs.le t.coe_nonneg,Real.toNNReal_coe,add_comm]
    rw [ha]
    exact DFunLike.congr_fun ((S).add t s.toNNReal) test
  have hp : (T (s+(t:ℝ)).toNNReal test : Space → ℝ) =ᵐ[ν]
      (fun x ↦ ∫ y, p t x y*g y ∂ν) := by
    rw [← he]
    have hop := GasketHeatKernel.operator_ae S (t:ℝ) ht u
    rw [Real.toNNReal_coe] at hop
    apply hop.trans
    apply Eventually.of_forall
    intro x
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    change p t x y*u y = p t x y*g y
    rw [hy]
  rw [overlap_as_integral s hs,overlap,inner_test _ _ hp]
  let : IsFiniteMeasure (normalized.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ,compact_mass]; exact ENNReal.one_lt_top⟩
  have hgm : Measurable g := profile_measurable s
  have hpm : Measurable (fun x ↦ ∫ y, p t x y*g y ∂ν) := by
    have hm : Measurable (fun z : Space × Space ↦ p t z.1 z.2) :=
      measurable_kernel.comp (measurable_const.prodMk measurable_id)
    exact (hm.mul (hgm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hgi : Integrable g (normalized.restrict K) := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Eventually.of_forall (profile_norm_le s hs))
  have hpi : Integrable (fun x ↦ ∫ y, p t x y*g y ∂ν) (normalized.restrict K) := by
    apply Integrable.of_bound hpm.aestronglyMeasurable 1
    apply Eventually.of_forall
    intro x
    have hrow := row_setIntegral t ht x univ MeasurableSet.univ g
    simp only [setIntegral_univ] at hrow
    rw [← hrow]
    have hn := norm_integral_le_of_norm_le_const
      (μ := GasketTransition.transition t x) (Eventually.of_forall (profile_norm_le s hs))
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one, mul_one] using hn
  rw [← integral_sub hgi hpi]
  exact exchange_bound t ht g hgm 1 (profile_norm_le s hs) κ D hκ hD hb

end BCCK.GasketCompactIndicatorHeat
