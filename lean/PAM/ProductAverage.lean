module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Literal averaging over an independent probability coordinate

Averaging is defined by the actual section integral. Its measurability, finite-real-exponent
contraction, and continuous linear action are proved before any Gaussian specialization.
The exponent is unchanged: this module supplies no hypercontractive estimate.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace PAM.ProductAverage

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure ν]
variable {p : ℝ≥0∞}

/-- The actual integral in the independent coordinate. -/
def average (F : A × B → ℝ) (x : A) : ℝ := ∫ y, F (x, y) ∂ν

/-- Section averaging preserves a.e. strong measurability. -/
theorem aestronglyMeasurable_average {F : A × B → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    AEStronglyMeasurable (average (ν := ν) F) μ :=
  hF.integral_prod_right'

/-- Actual averaging respects product-a.e. equality, including noncanonical representatives. -/
theorem average_congr_ae {F H : A × B → ℝ} (h : F =ᵐ[μ.prod ν] H) :
    average (ν := ν) F =ᵐ[μ] average (ν := ν) H := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact integral_congr_ae hx

/-- Averaging contracts every finite real exponent at least one.
No section-integrability or output-integrability premise is needed. -/
theorem eLpNorm_average_le (hp : 1 ≤ p) (hpt : p ≠ ⊤) {F : A × B → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLpNorm (average (ν := ν) F) p μ ≤ eLpNorm F p (μ.prod ν) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (aestronglyMeasurable_average hF),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hF]
  apply ENNReal.rpow_le_rpow
  · calc
      (∫⁻ x, ‖average (ν := ν) F x‖ₑ ^ p.toReal ∂μ) ≤
          ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ^ p.toReal ∂ν ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hF.prodMk_left] with x hx
        have hle : ‖average (ν := ν) F x‖ₑ ≤ eLpNorm (fun y ↦ F (x, y)) p ν :=
          (enorm_integral_le_lintegral_enorm _).trans
            ((lintegral_enorm_le_eLpNorm_one).trans
              (eLpNorm_le_eLpNorm_of_exponent_le hp))
        calc
          _ ≤ (eLpNorm (fun y ↦ F (x, y)) p ν) ^ p.toReal :=
            ENNReal.rpow_le_rpow hle hpr.le
          _ = _ := by
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hx,
              ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpr.ne', ENNReal.rpow_one]
      _ = _ := (lintegral_prod _ (hF.enorm.pow_const _)).symm
  · positivity

/-- Product Lp membership gives genuine a.e. integrability of every averaged section. -/
theorem integrable_sections [IsFiniteMeasure μ] (hp : 1 ≤ p) {F : A × B → ℝ}
    (hF : MemLp F p (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ F (x, y)) ν :=
  (hF.integrable hp).prod_right_ae

/-- The literal average belongs to the same finite-exponent Lp space. -/
theorem memLp_average (hp : 1 ≤ p) (hpt : p ≠ ⊤) {F : A × B → ℝ}
    (hF : MemLp F p (μ.prod ν)) : MemLp (average (ν := ν) F) p μ :=
  (eLpNorm_average_le hp hpt hF.aestronglyMeasurable).trans_lt hF.eLpNorm_lt_top

variable [Fact (1 ≤ p)]

/-- The Lp class of the literal average. -/
def value (hpt : p ≠ ⊤) (F : Lp ℝ p (μ.prod ν)) : Lp ℝ p μ :=
  (memLp_average (Fact.out : 1 ≤ p) hpt (Lp.memLp F)).toLp (average (ν := ν) F)

/-- The constructed class has the literal section integral as its representative a.e. -/
theorem value_ae_eq (hpt : p ≠ ⊤) (F : Lp ℝ p (μ.prod ν)) :
    value hpt F =ᵐ[μ] average (ν := ν) F := MemLp.coeFn_toLp _

/-- The averaging class is additive, with all actual section integrals justified. -/
theorem value_add [IsFiniteMeasure μ] (hpt : p ≠ ⊤) (F H : Lp ℝ p (μ.prod ν)) :
    value hpt (F + H) = value hpt F + value hpt H := by
  apply Lp.ext
  filter_upwards [value_ae_eq hpt (F + H), value_ae_eq hpt F, value_ae_eq hpt H,
    Lp.coeFn_add (value hpt F) (value hpt H), Measure.ae_ae_of_ae_prod (Lp.coeFn_add F H),
    integrable_sections (Fact.out : 1 ≤ p) (Lp.memLp F),
    integrable_sections (Fact.out : 1 ≤ p) (Lp.memLp H)] with x hsum hF hH hadd hFH hi hj
  simp only [Pi.add_apply] at hadd hFH
  rw [hsum, hadd, hF, hH]
  exact (integral_congr_ae hFH).trans (integral_add hi hj)

/-- The averaging class is homogeneous for every real scalar. -/
theorem value_smul (hpt : p ≠ ⊤) (c : ℝ) (F : Lp ℝ p (μ.prod ν)) :
    value hpt (c • F) = c • value hpt F := by
  apply Lp.ext
  filter_upwards [value_ae_eq hpt (c • F), value_ae_eq hpt F,
    Lp.coeFn_smul c (value hpt F), Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c F)]
    with x hsmul hF hc hcf
  simp only [Pi.smul_apply, smul_eq_mul] at hc hcf
  rw [hsmul, hc, hF]
  exact (integral_congr_ae hcf).trans (integral_const_mul c _)

/-- The class norm has contraction constant one, independent of the probability spaces. -/
theorem norm_value_le (hpt : p ≠ ⊤) (F : Lp ℝ p (μ.prod ν)) :
    ‖value hpt F‖ ≤ ‖F‖ := by
  rw [value, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F)
    (eLpNorm_average_le (Fact.out : 1 ≤ p) hpt (Lp.aestronglyMeasurable F))

/-- The literal averaging map as a continuous linear contraction. -/
def operator [IsFiniteMeasure μ] (hpt : p ≠ ⊤) : Lp ℝ p (μ.prod ν) →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := value hpt
      map_add' := value_add hpt
      map_smul' := value_smul hpt } 1 (fun F ↦ by simpa using norm_value_le hpt F)

/-- The completed continuous linear map retains the literal averaging formula. -/
theorem operator_ae_eq [IsFiniteMeasure μ] (hpt : p ≠ ⊤) (F : Lp ℝ p (μ.prod ν)) :
    operator hpt F =ᵐ[μ] average (ν := ν) F := value_ae_eq hpt F

/-- Pairing with a retained-coordinate test is the genuine product integral. -/
theorem inner_operator [IsFiniteMeasure μ] (F : Lp ℝ 2 (μ.prod ν)) (g : Lp ℝ 2 μ) :
    inner ℝ g (operator (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) F) =
      ∫ z, g z.1 * F z ∂μ.prod ν := by
  have hg : MemLp (fun z : A × B ↦ g z.1) 2 (μ.prod ν) :=
    (Lp.memLp g).comp_measurePreserving measurePreserving_fst
  have hi : Integrable (fun z : A × B ↦ g z.1 * F z) (μ.prod ν) :=
    (hg.mul (r := 1) (Lp.memLp F)).integrable le_rfl
  rw [L2.inner_def]
  calc
    _ = ∫ x, g x * (∫ y, F (x, y) ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [operator_ae_eq (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) F] with x hx
      simp only [Real.inner_apply, hx, average]
    _ = ∫ x, ∫ y, g x * F (x, y) ∂ν ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x ↦ (integral_const_mul (g x) _).symm)
    _ = _ := (integral_prod _ hi).symm

end PAM.ProductAverage
