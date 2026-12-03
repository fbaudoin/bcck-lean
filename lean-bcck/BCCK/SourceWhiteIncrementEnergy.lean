module
public import BCCK.WhiteHeatIncrementEnergy
public import BCCK.HeatAbsoluteSpaceDifference

/-! # Original white heat increment masses at their distinct source exponents -/
@[expose] public section
open MeasureTheory Filter Set
noncomputable section
set_option quotPrecheck false
namespace BCCK.SourceWhiteIncrementEnergy

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
local notation "hu" => SourceHeatAbsoluteTimeDifference.uniform_upper p r dw q c C hc hC hupper
local notation "timeAt" => fun T : ℝ ↦ volume.restrict (Ioc (0 : ℝ) T)

omit [MetricSpace X] [SFinite μ] in
/-- The actual squared mass is determined by the magnitude of the physical representative. -/
theorem square_mass {f : X → ℝ} (F : Lp ℝ 2 μ)
    (hF : (F : X → ℝ) =ᵐ[μ] (fun z ↦ |f z|)) :
    (∫ z, f z ^ 2 ∂μ) = ‖F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hF] with z hz
  rw [hz, ← sq, sq_abs]

include k hq hc hC hlower hupper in
/-- The true original white spatial mass has the source square-distance exponent. -/
theorem space_fixed (κ W θ : ℝ) (hW : 0 < W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (hθ : 0 < θ) (hθ1 : θ < 1) (ha : -1 < -r-2*κ*θ/dw) :
    ∀ T t, 0 ≤ t → t ≤ T → ∀ x y : X,
      Integrable (fun a ↦ (HeatIncrementWeights.space p t x y a)^2) (((timeAt) T).prod μ) ∧
      (∫ a, (HeatIncrementWeights.space p t x y a)^2 ∂((timeAt) T).prod μ) ≤
        (SourceHeatAbsoluteSpaceDifference.whiteCoefficient r dw q c C κ W θ) * dist x y ^ (2*κ*θ) * (t ^ (-r-2*κ*θ/dw+1) / (-r-2*κ*θ/dw+1)) := by
  let L := SourceHeatAbsoluteSpaceDifference.whiteCoefficient r dw q c C κ W θ
  have hL : 0 ≤ L := by unfold L SourceHeatAbsoluteSpaceDifference.whiteCoefficient; positivity
  have hb := SourceHeatAbsoluteSpaceDifference.white_norm_sq_scaling_fixed μ p k r dw q c C hq hc hC hlower hupper κ W hW hw θ hθ hθ1
  intro T t ht htT x y
  refine WhiteHeatIncrementEnergy.space μ p k.measurable T (L*dist x y^(2*κ*θ)) _ t
    (mul_nonneg hL (Real.rpow_nonneg dist_nonneg _)) ha ht htT x y ?_
  intro v hv
  have hrx := HeatRows.memLp_row μ p k.measurable k.symmetric k.chapman v hv x
  have hry := HeatRows.memLp_row μ p k.measurable k.symmetric k.chapman v hv y
  refine ⟨(hrx.sub hry).integrable_sq,?_⟩
  rw [square_mass μ _ (HeatAbsoluteSpaceDifference.whiteVector_ae μ p k.measurable
    k.symmetric k.chapman v hv x y)]
  exact hb v hv x y

include k hq hc hC hlower hupper in
/-- The true original white spatial mass has the source square-distance exponent. -/
theorem space (κ W θ : ℝ) (hW : 0 < W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (hθ : 0 < θ) (hθ1 : θ < 1) (ha : -1 < -r-2*κ*θ/dw) :
    ∃ L : ℝ, 0 < L ∧ ∀ T t, 0 ≤ t → t ≤ T → ∀ x y : X,
      Integrable (fun a ↦ (HeatIncrementWeights.space p t x y a)^2) (((timeAt) T).prod μ) ∧
      (∫ a, (HeatIncrementWeights.space p t x y a)^2 ∂((timeAt) T).prod μ) ≤
        L * dist x y ^ (2*κ*θ) * (t ^ (-r-2*κ*θ/dw+1) / (-r-2*κ*θ/dw+1)) :=
  ⟨SourceHeatAbsoluteSpaceDifference.whiteCoefficient r dw q c C κ W θ,
    SourceHeatAbsoluteSpaceDifference.whiteCoefficient_pos r dw q c C κ W θ hq hc hC hW hθ1,
    space_fixed μ p k r dw q c C hq hc hC hlower hupper κ W θ hW hw hθ hθ1 ha⟩

variable (s : SourceHeatKernelProperties.SemigroupData μ p)

include k hr hq hc hC hlower hupper s in
/-- The true original white earlier time mass has the source lag and increment exponents. -/
theorem time_fixed (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (ha : -1 < -r-2*θ) :
    ∀ T a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ y : X,
      Integrable (fun z ↦ (HeatIncrementWeights.time p b a y z)^2) (((timeAt) T).prod μ) ∧
      (∫ z, (HeatIncrementWeights.time p b a y z)^2 ∂((timeAt) T).prod μ) ≤
        (SourceHeatAbsoluteTimeDifference.whiteCoefficient r q c C θ) * (b-a)^(2*θ) * (a^(-r-2*θ+1)/(-r-2*θ+1)) := by
  let L := SourceHeatAbsoluteTimeDifference.whiteCoefficient r q c C θ
  have hL : 0 ≤ L := by unfold L SourceHeatAbsoluteTimeDifference.whiteCoefficient; positivity
  have hb := SourceHeatAbsoluteTimeDifference.white_norm_sq_scaling_fixed μ p k r dw q c C hr hq hc hC hlower hupper s θ hθ hθ1
  intro T a b ha0 hab hbT y
  refine WhiteHeatIncrementEnergy.time μ p k.measurable T (L*(b-a)^(2*θ)) _ a b
    (mul_nonneg hL (Real.rpow_nonneg (sub_nonneg.mpr hab) _)) ha ha0 hab hbT y ?_
  intro u hu'
  have h₁ : 0 < a-u := sub_pos.mpr hu'.2
  have h₂ : a-u ≤ b-u := sub_le_sub_right hab u
  have h₃ := h₁.trans_le h₂
  have hfa := HeatRows.memLp_row μ p k.measurable k.symmetric k.chapman (a-u) h₁ y
  have hfb := HeatRows.memLp_row μ p k.measurable k.symmetric k.chapman (b-u) h₃ y
  refine ⟨(hfb.sub hfa).integrable_sq,?_⟩
  rw [square_mass μ _ (HeatAbsoluteTimeDifference.whiteVector_ae μ p k.measurable
    k.symmetric k.chapman (a-u) (b-u) h₁ h₃ y)]
  have he : b-u-(a-u) = b-a := by ring
  simpa only [he] using hb (a-u) (b-u) h₁ h₂ y

include k hr hq hc hC hlower hupper s in
/-- The true original white earlier time mass has the source lag and increment exponents. -/
theorem time (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (ha : -1 < -r-2*θ) :
    ∃ L : ℝ, 0 < L ∧ ∀ T a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ y : X,
      Integrable (fun z ↦ (HeatIncrementWeights.time p b a y z)^2) (((timeAt) T).prod μ) ∧
      (∫ z, (HeatIncrementWeights.time p b a y z)^2 ∂((timeAt) T).prod μ) ≤
        L * (b-a)^(2*θ) * (a^(-r-2*θ+1)/(-r-2*θ+1)) :=
  ⟨SourceHeatAbsoluteTimeDifference.whiteCoefficient r q c C θ,
    SourceHeatAbsoluteTimeDifference.whiteCoefficient_pos r q c C θ hq hc hC hθ1,
    time_fixed μ p k r dw q c C hr hq hc hC hlower hupper s θ hθ hθ1 ha⟩

include k hc hC hupper in
/-- The original white short interval uses the literal doubled-time diagonal. -/
theorem short (ha : -1 < -r) :
    ∀ T a b, 0 < a → a ≤ b → b ≤ T → ∀ y : X,
      Integrable (fun z ↦ (HeatIncrementWeights.short p b a y z)^2) (((timeAt) T).prod μ) ∧
      (∫ z, (HeatIncrementWeights.short p b a y z)^2 ∂((timeAt) T).prod μ) ≤
       (C*2^(-r))*((b-a)^(-r+1)/(-r+1)) := by
  intro T a b ha0 hab hbT y
  refine WhiteHeatIncrementEnergy.short μ p k.measurable T (C*2^(-r)) _ a b
    (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)) ha ha0 hab hbT y ?_
  intro v hv
  refine ⟨(HeatRows.memLp_row μ p k.measurable k.symmetric k.chapman v hv y).integrable_sq,?_⟩
  have hnorm : (∫ z, (p v y z)^2 ∂μ) =
      ‖HeatRows.row μ p k.measurable k.symmetric k.chapman v hv y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [HeatRows.row_ae μ p k.measurable k.symmetric k.chapman v hv y] with z hz
    rw [hz,sq]
  rw [hnorm,HeatRows.norm_row_sq]
  have hh := hu (v+v) (add_pos hv hv) y y
  rw [← two_mul,Real.mul_rpow (by norm_num) hv.le] at hh
  simpa only [mul_assoc, two_mul] using hh

end BCCK.SourceWhiteIncrementEnergy
