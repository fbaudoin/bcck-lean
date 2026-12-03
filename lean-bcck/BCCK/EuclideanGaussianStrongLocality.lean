module

public import BCCK.EuclideanGaussianClosedForm
public import BCCK.HeatDifferenceEnergy
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Strong locality of the actual Euclidean Gaussian closed form -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace BCCK.EuclideanGaussianStrongLocality

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianSemigroup
open EuclideanGaussianClosedForm

variable (n : ℕ)
local notation "X" => Space n
local notation "μ" => (volume : Measure (Space n))
local notation "F" => Lp ℝ 2 (volume : Measure (Space n))
local notation "p" => sourceKernel n
local notation "P" => (semigroup n).operator
local notation "j" => inclusion n
local notation "E" => energy n

/-- The real signed mixed spatial difference at positive time. -/
def mixed (t : ℝ) (f g : F) (z : X × X) : ℝ :=
  p t z.1 z.2 * (f z.1-f z.2) * (g z.1-g z.2)

/-- The spatially polarized finite-time heat energy. -/
def mixedEnergy (t : ℝ) (f g : F) : ℝ :=
  (∫ z, mixed n t f g z ∂Measure.prod μ μ) / (2*t)

private theorem diagonal_eq (t : ℝ) (ht : 0 < t) (f : F) :
    Integrable (fun z : X × X ↦ p t z.1 z.2 * (f z.1-f z.2)^2) (Measure.prod μ μ) ∧
    (∫ z : X × X, p t z.1 z.2 * (f z.1-f z.2)^2 ∂Measure.prod μ μ) =
      2 * t * SemigroupEnergyEstimates.finiteEnergy P t f := by
  let k := properties n
  let hm := k.measurable.comp (measurable_const.prodMk measurable_id :
    Measurable (fun z : X × X ↦ (t,z)))
  let T := HeatL2Operator.operator μ (p t) hm (k.nonneg t ht) (k.mass t ht)
    (upperConstant n * t^(-((n:ℝ)/2))) (uniform_upper n t ht) (k.symmetric t)
  have hT : T f = SourceSemigroupKernelSymmetry.extend P t f := by
    apply Lp.ext
    have hk := (semigroup n).kernel t.toNNReal (Real.toNNReal_pos.mpr ht) f
    rw [Real.coe_toNNReal _ ht.le] at hk
    exact (HeatL2Operator.operator_ae μ (p t) hm (k.nonneg t ht) (k.mass t ht)
      (upperConstant n * t^(-((n:ℝ)/2))) (uniform_upper n t ht) (k.symmetric t) f).trans hk.symm
  obtain ⟨hi, he⟩ := HeatDifferenceEnergy.difference_eq μ (p t) hm
    (k.nonneg t ht) (k.mass t ht) (k.symmetric t)
    (upperConstant n * t^(-((n:ℝ)/2))) (uniform_upper n t ht) f
  refine ⟨hi, ?_⟩
  change _ = 2 * (‖f‖^2 - inner ℝ f (T f)) at he
  rw [he, hT, SemigroupEnergyEstimates.finiteEnergy, real_inner_self_eq_norm_sq]
  field_simp

private theorem abs_mul_le_half_squares (a b : ℝ) :
    |a*b| ≤ (a^2+b^2)/2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]

private theorem mixed_integrable (t : ℝ) (ht : 0 < t) (f g : F) :
    Integrable (mixed n t f g) (Measure.prod μ μ) := by
  have h₁ := (diagonal_eq n t ht f).1
  have h₂ := (diagonal_eq n t ht g).1
  apply ((h₁.add h₂).div_const (2:ℝ)).mono'
  · unfold mixed
    exact (((properties n).measurable.comp (measurable_const.prodMk measurable_id :
      Measurable (fun z : X × X ↦ (t,z)))).mul
      (((Lp.stronglyMeasurable f).measurable.comp measurable_fst).sub
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)) |>.mul
      (((Lp.stronglyMeasurable g).measurable.comp measurable_fst).sub
        ((Lp.stronglyMeasurable g).measurable.comp measurable_snd))).aestronglyMeasurable
  · filter_upwards [] with z
    rw [Real.norm_eq_abs]
    change |p t z.1 z.2 * (f z.1-f z.2) * (g z.1-g z.2)| ≤
      (p t z.1 z.2 * (f z.1-f z.2)^2 + p t z.1 z.2 * (g z.1-g z.2)^2)/2
    rw [mul_assoc, abs_mul, abs_of_nonneg ((properties n).nonneg t ht z.1 z.2)]
    calc
      _ ≤ p t z.1 z.2 * (((f z.1-f z.2)^2+(g z.1-g z.2)^2)/2) :=
        mul_le_mul_of_nonneg_left (abs_mul_le_half_squares _ _) ((properties n).nonneg t ht _ _)
      _ = _ := by ring

private theorem mixedEnergy_eq (t : ℝ) (ht : 0 < t) (f g : F) :
    2 * mixedEnergy n t f g =
      SemigroupEnergyEstimates.finiteEnergy P t (f+g) -
        SemigroupEnergyEstimates.finiteEnergy P t f -
        SemigroupEnergyEstimates.finiteEnergy P t g := by
  obtain ⟨hf, hfi⟩ := diagonal_eq n t ht f
  obtain ⟨hg, hgi⟩ := diagonal_eq n t ht g
  obtain ⟨_, hfg⟩ := diagonal_eq n t ht (f+g)
  have he : (fun z : X × X ↦ p t z.1 z.2 * ((f+g) z.1-(f+g) z.2)^2) =ᵐ[Measure.prod μ μ]
      (fun z ↦ p t z.1 z.2 * (f z.1-f z.2)^2 + p t z.1 z.2 * (g z.1-g z.2)^2 +
        2 * mixed n t f g z) := by
    filter_upwards
      [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f g),
       Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add f g)] with z h₁ h₂
    change (f+g) z.1 = f z.1 + g z.1 at h₁
    change (f+g) z.2 = f z.2 + g z.2 at h₂
    rw [h₁, h₂, mixed]
    ring
  have hsum := integral_add (hf.add hg) ((mixed_integrable n t ht f g).const_mul 2)
  simp only [Pi.add_apply] at hsum
  rw [integral_congr_ae he, hsum, integral_add hf hg, integral_const_mul, hfi, hgi] at hfg
  unfold mixedEnergy
  rw [← mul_div_assoc, div_eq_iff (ne_of_gt (show 0 < 2*t by positivity))]
  linear_combination hfg

/-- Polarized heat differences converge to the actual bilinear form. -/
theorem tendsto_mixedEnergy (u v : SpaceOfForm n) :
    Tendsto (fun t : ℝ ↦ mixedEnergy n t (j u) (j v)) (𝓝[>] 0) (𝓝 (E u v)) := by
  have ht (w : SpaceOfForm n) := OriginalHeatEnergy.tendsto_finiteEnergy μ p
    (continuousOn_sourceKernel n) (properties n).nonneg (properties n).mass
    (fun t _ x y ↦ (properties n).symmetric t x y)
    ((n:ℝ)/2) (upperConstant n) (uniform_upper n) (semigroup n) w
  have he : (E (u+v) (u+v) - E u u - E v v)/2 = E u v := by
    have hs (a b : SpaceOfForm n) : E a b = E b a :=
      ResolventEnergySpace.completedEnergy_symm _ _ _ _ a b
    have hl (a b c : SpaceOfForm n) : E (a+b) c = E a c + E b c :=
      ResolventEnergySpace.completedEnergy_add_left _ _ _ _ a b c
    have hr (a b c : SpaceOfForm n) : E a (b+c) = E a b + E a c := by
      rw [hs a (b+c), hl, hs b a, hs c a]
    rw [hl, hr, hr, hs v u]
    ring
  have h := (((ht (u+v)).sub (ht u)).sub (ht v)).div_const (2:ℝ)
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have h := mixedEnergy_eq n t ht' (j u) (j v)
  rw [← map_add] at h
  change (_ - _ - _) / 2 = _
  linarith

private theorem offDiagonal_le (d t : ℝ) (hd : 0 ≤ d) (ht : 0 < t) (x y : X)
    (hxy : d ≤ dist x y) :
    p t x y ≤ (Real.sqrt 2)^n * Real.exp (-(d^2)/(8*t)) * p (2*t) x y := by
  have ht' : 0 < 2*t := by positivity
  simp only [sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht,
    PositiveTimeHeat.zeroExtend_of_pos _ ht', kernel_formula t ht, kernel_formula (2*t) ht']
  have hscale : Real.sqrt (4*Real.pi*(2*t)) = Real.sqrt 2*Real.sqrt (4*Real.pi*t) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hcoef : (Real.sqrt 2)^n * (Real.sqrt (4*Real.pi*(2*t)))⁻¹ ^ n =
      (Real.sqrt (4*Real.pi*t))⁻¹ ^ n := by
    rw [hscale, ← mul_pow]
    congr 1
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2),
      Real.sqrt_ne_zero'.mpr (by positivity : 0 < 4*Real.pi*t)]
  rw [mul_mul_mul_comm, hcoef, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hc : d^2 ≤ (dist x y)^2 := pow_le_pow_left₀ hd hxy _
  rw [show 4*(2*t) = 8*t from by ring, ← add_div,
      show -(dist x y)^2/(4*t) = (-(dist x y)^2-(dist x y)^2)/(8*t) from by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem zero_of_near {K U : Set X} {d c : ℝ} (f g : F)
    (hKU : K ⊆ U) (hsep : ∀ x ∈ K, ∀ y ∉ U, d ≤ dist x y)
    (hconst : ∀ᵐ x ∂μ, x ∈ U → f x = c) (hsupp : ∀ᵐ x ∂μ, x ∉ K → g x = 0) :
    ∀ᵐ z : X × X ∂Measure.prod μ μ,
      dist z.1 z.2 < d → (f z.1-f z.2)*(g z.1-g z.2) = 0 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hconst, Measure.quasiMeasurePreserving_snd.ae hconst,
    Measure.quasiMeasurePreserving_fst.ae hsupp, Measure.quasiMeasurePreserving_snd.ae hsupp] with z h₁ h₂ h₃ h₄ hnear
  by_cases hx : z.1 ∈ K
  · have hy : z.2 ∈ U := by
      by_contra hn
      exact (not_le_of_gt hnear) (hsep _ hx _ hn)
    rw [h₁ (hKU hx), h₂ hy, sub_self, zero_mul]
  by_cases hy : z.2 ∈ K
  · have hx' : z.1 ∈ U := by
      by_contra hn
      exact (not_le_of_gt hnear) ((dist_comm z.2 z.1) ▸ hsep _ hy _ hn)
    rw [h₁ hx', h₂ (hKU hy), sub_self, zero_mul]
  rw [h₃ hx, h₄ hy, sub_self, mul_zero]

private theorem offDiagonal_tendsto (d : ℝ) (hd : 0 < d) :
    Tendsto (fun t : ℝ ↦ (Real.sqrt 2)^n * Real.exp (-(d^2)/(8*t)))
      (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (show -(d^2)/8 < 0 from div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hd _)) (by norm_num))
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))).const_mul ((Real.sqrt 2)^n)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv, mul_assoc]

private theorem mixedEnergy_le (d t : ℝ) (hd : 0 ≤ d) (ht : 0 < t) (f g : F)
    (hzero : ∀ᵐ z : X × X ∂Measure.prod μ μ,
      dist z.1 z.2 < d → (f z.1-f z.2)*(g z.1-g z.2) = 0) :
    |mixedEnergy n t f g| ≤ (Real.sqrt 2)^n * Real.exp (-(d^2)/(8*t)) *
      (SemigroupEnergyEstimates.finiteEnergy P (2*t) f +
        SemigroupEnergyEstimates.finiteEnergy P (2*t) g) := by
  let A := (Real.sqrt 2)^n * Real.exp (-(d^2)/(8*t))
  let D (w : F) (z : X × X) := p (2*t) z.1 z.2 * (w z.1-w z.2)^2
  have ht' : 0 < 2*t := by positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hf, hfi⟩ := diagonal_eq n (2*t) ht' f
  obtain ⟨hg, hgi⟩ := diagonal_eq n (2*t) ht' g
  have hbound : ∀ᵐ z : X × X ∂Measure.prod μ μ,
      |mixed n t f g z| ≤ (A / 2) * (D f z + D g z) := by
    filter_upwards [hzero] with z hz
    rw [mixed, mul_assoc, abs_mul, abs_of_nonneg ((properties n).nonneg t ht _ _)]
    have hp := (properties n).nonneg (2*t) ht' z.1 z.2
    by_cases hz' : dist z.1 z.2 < d
    · rw [hz hz', abs_zero, mul_zero]
      dsimp [D]
      positivity
    calc
      _ ≤ (A * p (2*t) z.1 z.2) * |(f z.1-f z.2)*(g z.1-g z.2)| :=
        mul_le_mul_of_nonneg_right (offDiagonal_le n d t hd ht _ _ (not_lt.mp hz')) (abs_nonneg _)
      _ ≤ (A * p (2*t) z.1 z.2) * (((f z.1-f z.2)^2+(g z.1-g z.2)^2)/2) :=
        mul_le_mul_of_nonneg_left (abs_mul_le_half_squares _ _) (mul_nonneg hA hp)
      _ = _ := by dsimp [D]; ring
  rw [mixedEnergy, abs_div, abs_of_pos ht', div_le_iff₀ ht']
  change |∫ z, mixed n t f g z ∂Measure.prod μ μ| ≤ A * (_ + _) * (2*t)
  calc
    _ ≤ ∫ z, |mixed n t f g z| ∂Measure.prod μ μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, (A/2) * (D f z + D g z) ∂Measure.prod μ μ :=
      integral_mono_ae (mixed_integrable n t ht f g).abs ((hf.add hg).const_mul (A/2)) hbound
    _ = _ := by
      rw [integral_const_mul, integral_add hf hg]
      change (A/2) * ((∫ z, D f z ∂Measure.prod μ μ) + (∫ z, D g z ∂Measure.prod μ μ)) = _
      rw [show (∫ z, D f z ∂Measure.prod μ μ) = _ from hfi,
        show (∫ z, D g z ∂Measure.prod μ μ) = _ from hgi]
      ring

/-- Strong locality on the actual closed Gaussian form, stated for
almost-everywhere constancy on an open neighborhood of a compact essential
support. Both form arguments may be arbitrary original real spatial classes. -/
theorem strongLocality (u v : SpaceOfForm n) (K U : Set X) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (c : ℝ)
    (hconst : ∀ᵐ x ∂μ, x ∈ U → j u x = c)
    (hsupp : ∀ᵐ x ∂μ, x ∉ K → j v x = 0) :
    E u v = 0 := by
  have hdis : Disjoint K Uᶜ := Set.disjoint_compl_right_iff_subset.mpr hKU
  obtain ⟨d, hd, hsep⟩ := Metric.exists_pos_forall_lt_edist hK hU.isClosed_compl hdis
  have hsep' : ∀ x ∈ K, ∀ y ∉ U, (d:ℝ) ≤ dist x y := by
    intro x hx y hy
    rw [dist_edist]
    exact ((ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (edist_ne_top x y)).mpr
      (hsep x hx y hy)).le
  have hzero := zero_of_near n (j u) (j v) hKU hsep' hconst hsupp
  have htime : Tendsto (fun t : ℝ ↦ 2*t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun t : ℝ ↦ 2*t) := by fun_prop
      simpa only [mul_zero] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),
      eventually_nhdsWithin_of_forall fun _ ht ↦ mul_pos zero_lt_two ht⟩
  have ht (w : SpaceOfForm n) := OriginalHeatEnergy.tendsto_finiteEnergy μ p
    (continuousOn_sourceKernel n) (properties n).nonneg (properties n).mass
    (fun t _ x y ↦ (properties n).symmetric t x y)
    ((n:ℝ)/2) (upperConstant n) (uniform_upper n) (semigroup n) w
  have hlim := (offDiagonal_tendsto n d (NNReal.coe_pos.mpr hd)).mul
    (((ht u).add (ht v)).comp htime)
  rw [zero_mul] at hlim
  have hn : Tendsto (fun t : ℝ ↦ mixedEnergy n t (j u) (j v)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Real.norm_eq_abs, Function.comp_apply] using
      mixedEnergy_le n d t (NNReal.coe_nonneg d) ht (j u) (j v) hzero
  exact tendsto_nhds_unique (tendsto_mixedEnergy n u v) hn

end BCCK.EuclideanGaussianStrongLocality
