module
public import BCCK.ColoredHeatIncrementEnergy
public import BCCK.AbsoluteCovarianceNorm
public import BCCK.HeatAbsoluteSpaceDifference

/-! # Original colored heat increment masses at the source exponents -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.SourceColoredIncrementEnergy

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r)
local notation "hu" => SourceHeatAbsoluteTimeDifference.uniform_upper p r dw q c C hc hC hupper
local notation "rk" => RieszKernel.kernel γ p
local notation "hK" => RieszKernel.measurable γ p k.measurable
local notation "E" => fun T ↦ AdmissibleJointFields.energy (volume.restrict (Ioc (0 : ℝ) T)) μ (K := rk)

include hq hc hC hlower hupper k hγ h2γr in
/-- Actual full Riesz covariance mass of the spatial increment has the source spatial power. -/
theorem space_fixed (κ W θ : ℝ) (hW : 0 < W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    (ha : -1 < 2*γ-r-2*κ*θ/dw) :
    ∀ T t, 0 ≤ t → t ≤ T → ∀ x y : X,
      (E) T (HeatIncrementWeights.space p t x y) < ∞ ∧
      ((E) T (HeatIncrementWeights.space p t x y)).toReal ≤
        (SourceHeatAbsoluteSpaceDifference.coefficient γ r dw q c C κ W θ) * dist x y ^ (2*κ*θ) * (t ^ (2*γ-r-2*κ*θ/dw+1) / (2*γ-r-2*κ*θ/dw+1)) := by
  let L := SourceHeatAbsoluteSpaceDifference.coefficient γ r dw q c C κ W θ
  have hL : 0 ≤ L := by unfold L SourceHeatAbsoluteSpaceDifference.coefficient; positivity
  have hb := SourceHeatAbsoluteSpaceDifference.norm_sq_scaling_fixed μ p k r dw q c C hq hc hC hlower hupper γ hγ h2γr κ W hW hw θ hθ hθ1
  intro T t ht htT x y
  refine ColoredHeatIncrementEnergy.space (K := rk) μ p T (L*dist x y^(2*κ*θ)) _ t
    (mul_nonneg hL (Real.rpow_nonneg dist_nonneg _)) ha ht htT x y ?_
  intro v hv
  let f := HeatAbsoluteSpaceDifference.test μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ h2γr v hv x y
  rw [← AbsoluteCovarianceNorm.energy_abs μ (K := rk) (fun z ↦ p v x z-p v y z)]
  change AdmissibleTests.energy μ rk f ≤ _
  rw [AbsoluteCovarianceNorm.energy_eq μ hK f (fun z ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hb v hv x y)

include hq hc hC hlower hupper k hγ h2γr in
/-- Actual full Riesz covariance mass of the spatial increment has the source spatial power. -/
theorem space (κ W θ : ℝ) (hW : 0 < W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    (ha : -1 < 2*γ-r-2*κ*θ/dw) :
    ∃ L : ℝ, 0 < L ∧ ∀ T t, 0 ≤ t → t ≤ T → ∀ x y : X,
      (E) T (HeatIncrementWeights.space p t x y) < ∞ ∧
      ((E) T (HeatIncrementWeights.space p t x y)).toReal ≤
        L * dist x y ^ (2*κ*θ) * (t ^ (2*γ-r-2*κ*θ/dw+1) / (2*γ-r-2*κ*θ/dw+1)) :=
  ⟨SourceHeatAbsoluteSpaceDifference.coefficient γ r dw q c C κ W θ,
    SourceHeatAbsoluteSpaceDifference.coefficient_pos γ r dw q c C κ W θ hq hc hC hW hθ1,
    space_fixed μ p k r dw q c C hq hc hC hlower hupper γ hγ h2γr κ W θ hW hw hθ hθ1 ha⟩

variable (s : SourceHeatKernelProperties.SemigroupData μ p)

include k hr hq hc hC hlower hupper hγ h2γr s in
/-- Actual full covariance mass of the earlier time difference has the source temporal power. -/
theorem time_fixed (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (ha : -1 < 2*γ-r-2*θ) :
    ∀ T a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ y : X,
      (E) T (HeatIncrementWeights.time p b a y) < ∞ ∧
      ((E) T (HeatIncrementWeights.time p b a y)).toReal ≤
        (SourceHeatAbsoluteTimeDifference.coefficient γ r q c C θ) * (b-a)^(2*θ) * (a^(2*γ-r-2*θ+1)/(2*γ-r-2*θ+1)) := by
  let L := SourceHeatAbsoluteTimeDifference.coefficient γ r q c C θ
  have hL : 0 ≤ L := by unfold L SourceHeatAbsoluteTimeDifference.coefficient; positivity
  have hb := SourceHeatAbsoluteTimeDifference.norm_sq_scaling_fixed μ p k r dw q c C hr hq hc hC hlower hupper s γ hγ h2γr θ hθ hθ1
  intro T a b ha0 hab hbT y
  refine ColoredHeatIncrementEnergy.time (K := rk) μ p T (L*(b-a)^(2*θ)) _ a b
    (mul_nonneg hL (Real.rpow_nonneg (sub_nonneg.mpr hab) _)) ha ha0 hab hbT y ?_
  intro u hu'
  have h₁ : 0 < a-u := sub_pos.mpr hu'.2
  have h₂ : a-u ≤ b-u := sub_le_sub_right hab u
  let f := HeatAbsoluteTimeDifference.test μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ h2γr (a-u) (b-u) h₁ (h₁.trans_le h₂) y
  rw [← AbsoluteCovarianceNorm.energy_abs μ (K := rk) (fun z ↦ p (b-u) y z-p (a-u) y z)]
  change AdmissibleTests.energy μ rk f ≤ _
  rw [AbsoluteCovarianceNorm.energy_eq μ hK f (fun z ↦ abs_nonneg _)]
  have he : b-u-(a-u) = b-a := by ring
  apply ENNReal.ofReal_le_ofReal
  rw [← he]
  exact hb (a-u) (b-u) h₁ h₂ y

include k hr hq hc hC hlower hupper hγ h2γr s in
/-- Actual full covariance mass of the earlier time difference has the source temporal power. -/
theorem time (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (ha : -1 < 2*γ-r-2*θ) :
    ∃ L : ℝ, 0 < L ∧ ∀ T a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ y : X,
      (E) T (HeatIncrementWeights.time p b a y) < ∞ ∧
      ((E) T (HeatIncrementWeights.time p b a y)).toReal ≤
        L * (b-a)^(2*θ) * (a^(2*γ-r-2*θ+1)/(2*γ-r-2*θ+1)) :=
  ⟨SourceHeatAbsoluteTimeDifference.coefficient γ r q c C θ,
    SourceHeatAbsoluteTimeDifference.coefficient_pos γ r q c C θ hq hc hC hθ1,
    time_fixed μ p k r dw q c C hr hq hc hC hlower hupper γ hγ h2γr s θ hθ hθ1 ha⟩

include k hc hC hupper hγ h2γr in
/-- Actual full Riesz mass on the short time interval has the original Gamma normalization. -/
theorem short (ha : -1 < 2*γ-r) :
    ∀ T a b, 0 < a → a ≤ b → b ≤ T → ∀ y : X,
      (E) T (HeatIncrementWeights.short p b a y) < ∞ ∧
      ((E) T (HeatIncrementWeights.short p b a y)).toReal ≤
        ((C * Real.Gamma (r-2*γ) / Real.Gamma r)*2^(2*γ-r)) *
          ((b-a)^(2*γ-r+1)/(2*γ-r+1)) := by
  intro T a b ha0 hab hbT y
  let L := (C * Real.Gamma (r-2*γ) / Real.Gamma r)*2^(2*γ-r)
  have hL : 0 ≤ L := mul_nonneg (div_nonneg
    (mul_nonneg hC.le (Real.Gamma_pos_of_pos (sub_pos.mpr h2γr)).le)
    (Real.Gamma_pos_of_pos ((mul_pos two_pos hγ).trans h2γr)).le)
    (Real.rpow_nonneg (by norm_num) _)
  refine ColoredHeatIncrementEnergy.short (K := rk) μ p T L _ a b hL ha ha0 hab hbT y ?_
  intro v hv
  rw [AdditiveHeatConvolution.energy_row μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu γ hγ h2γr hC.le v hv y]
  have hrow := RieszHeatRows.norm_row_sq_le μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu γ hγ h2γr hC.le v hv y
  rw [Real.mul_rpow (by norm_num) hv.le] at hrow
  exact ENNReal.ofReal_le_ofReal (by simpa only [L,mul_assoc] using hrow)

end BCCK.SourceColoredIncrementEnergy
