module
public import BCCK.GasketUnitWeightedEvolution
public import BCCK.GasketBallHeatPairing

/-! # Weighted ball-to-ball bounds at unit length -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketUnitWeightedAverage
open GasketDilationSpace GasketNormalizedMeasure GasketIntrinsicMetric
open GasketGlobalHarmonicWeight GasketHarmonicWeightBounds
open GasketUnitMixedEnergy GasketExponentialMultiplier
open GasketBallHeatPairing GasketHeatPointwiseUpper

local notation "B" => GasketBallVolume.ball
local notation "d" => distance
local notation "μ" => normalized
local notation "T" => GasketCanonicalSemigroup.operator
local notation "S" => GasketCanonicalSemigroup.semigroup

private theorem weighted_indicator (ψ : C(Space,ℝ)) (L : ℝ) (hb : ∀ z, |ψ z| ≤ L)
    (a H : ℝ) (x : Space) (r : ℝ) (hr : 0 < r)
    (h : ∀ z ∈ B x r, a*ψ z ≤ H) :
    ‖operator ψ L hb a (ballIndicator x r hr)‖ ≤ Real.exp H*‖ballIndicator x r hr‖ := by
  apply BoundedRealL2Multiplier.norm_on_support _ _ _ _ _ _ _ _ (Real.exp_pos H).le
  filter_upwards [ballIndicator_ae x r hr] with z hz hn
  have hzB : z ∈ B x r := by
    by_contra hnB
    exact hn (hz.trans (indicator_of_notMem hnB _))
  change |Real.exp (a*ψ z)| ≤ Real.exp H
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (h z hzB)

theorem exists_unit_bound :
    ∃ η ω : ℝ, 0 < η ∧ 0 ≤ ω ∧ ∀ t > 0, ∀ x y : Space, ∀ r > 0,
      r ≤ d x y/4 →
      normalizedAverage S t x y r ≤ Real.exp (ω*t - η*d x y/2 + 2*η*diameterBound) := by
  obtain ⟨η,ω,hη,hω,htwist⟩ := GasketUnitWeightedEvolution.exists_weighted_bound
  refine ⟨η,ω,hη,hω,fun t ht x y r hr hfar ↦ ?_⟩
  let L := d x y
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let ψ := capped y L
  let hb := fun z ↦ capped_bound y z hL
  let W := operator ψ L hb η
  let V := operator ψ L hb (-η)
  let f := ballIndicator y r hr
  let g := ballIndicator x r hr
  let t' := t.toNNReal
  have ht' : (t':ℝ) = t := Real.coe_toNNReal _ ht.le
  let a := η*(r+diameterBound)
  let b := -η*(L-r-diameterBound)
  have hY (z : Space) (hz : z ∈ B y r) : η*ψ z ≤ a := by
    have hzD : d y z < r := by rw [distance_comm y z]; exact hz
    apply mul_le_mul_of_nonneg_left _ hη.le
    have hgap := (abs_le.mp (weight_error y L z)).2
    have hc : clippedDistance y L z ≤ r :=
      (min_le_right _ _).trans hzD.le
    change GasketGlobalHarmonicWeight.weight y L z ≤ _
    linarith
  have hX (z : Space) (hz : z ∈ B x r) : -η*ψ z ≤ b := by
    have hzD : d z x < r := hz
    have htri := distance_triangle y z x
    rw [distance_comm y x] at htri
    have hclip : L-r ≤ clippedDistance y L z := by
      change L-r ≤ min L (d y z)
      apply le_min (sub_le_self _ hr.le)
      change L ≤ d y z + d z x at htri
      linarith
    have hgap := (abs_le.mp (weight_error y L z)).1
    change -η*ψ z ≤ -η*(L-r-diameterBound)
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hη.le)
    change _ ≤ GasketGlobalHarmonicWeight.weight y L z
    linarith
  have hf : ‖W f‖ ≤ Real.exp a*‖f‖ := weighted_indicator ψ L hb η a y r hr hY
  have hg : ‖V g‖ ≤ Real.exp b*‖g‖ := weighted_indicator ψ L hb (-η) b x r hr hX
  have hWV : W (V g) = g := by
    simpa only [neg_neg] using cancel ψ L hb (-η) g
  have hinner : inner ℝ (W (T t' f)) (V g) = inner ℝ (T t' f) g :=
    (symmetric ψ L hb η _ _).trans (congrArg (inner ℝ (T t' f)) hWV)
  have hnorm : ‖W (T t' f)‖ ≤ Real.exp (ω*t)*‖W f‖ := by
    have h := htwist y L hL t' f
    change ‖W (T t' f)‖ ≤ Real.exp (ω*(t':ℝ))*‖W f‖ at h
    rwa [ht'] at h
  have hta : ‖W (T t' f)‖ ≤ Real.exp (ω*t)*(Real.exp a*‖f‖) :=
    hnorm.trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  rw [normalizedAverage_eq t ht x y r hr]
  change inner ℝ (T t' f) g / (‖g‖*‖f‖) ≤ _
  have hnorms : 0 < ‖g‖*‖f‖ :=
    mul_pos (norm_ballIndicator_pos x r hr) (norm_ballIndicator_pos y r hr)
  rw [div_le_iff₀ hnorms,← hinner]
  have hex : ω*t+a+b ≤ ω*t - η*L/2 + 2*η*diameterBound := by
    dsimp [a,b]
    have hp := mul_le_mul_of_nonneg_left hfar hη.le
    change η*r ≤ η*(L/4) at hp
    linarith
  calc
    _ ≤ ‖W (T t' f)‖*‖V g‖ := real_inner_le_norm _ _
    _ ≤ (Real.exp (ω*t)*(Real.exp a*‖f‖))*(Real.exp b*‖g‖) :=
      mul_le_mul hta hg (norm_nonneg _) (by positivity)
    _ = Real.exp (ω*t+a+b)*(‖g‖*‖f‖) := by
      rw [Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex) hnorms.le

end BCCK.GasketUnitWeightedAverage
