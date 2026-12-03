module

public import BCCK.CovariancePairing
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Actual cutoff approximation of the full covariance-finite test class

The error is measured by the literal absolute covariance energy. Infinite
kernel values are retained, including on the diagonal. Pointwise eventual
cutoff inclusion makes each error density eventually exactly zero.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.AdmissibleApproximation
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

/-- The literal omitted part of an original measurable test. -/
def remainder (E : Set X) (f : X → ℝ) : X → ℝ := Eᶜ.indicator f

omit [MeasurableSpace X] in
/-- Every cutoff error is dominated by the original absolute test. -/
theorem abs_remainder_le (E : Set X) (f : X → ℝ) (x : X) :
    |remainder E f x| ≤ |f x| := by
  by_cases hx : x ∈ E <;> simp [remainder, hx]

omit [SFinite μ] in
/-- The entire original admissible class is stable under arbitrary measurable cutoffs. -/
theorem admissible_remainder (E : Set X) (hE : MeasurableSet E)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) :
    AdmissibleTests.Admissible μ K (remainder E f) :=
  AdmissibleTests.admissible_of_abs_le μ (hf.1.indicator hE.compl) hf (abs_remainder_le E f)

include hK
/-- Actual omitted covariance energy vanishes along any eventually exhaustive measurable cutoffs. -/
theorem energy_remainder_tendsto (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    (hexhaust : ∀ x, ∀ᶠ n in atTop, x ∈ E n)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) :
    Tendsto (fun n ↦ AdmissibleTests.energy μ K (remainder (E n) f)) atTop (𝓝 0) := by
  let F : ℕ → X × X → ℝ≥0∞ := fun n ↦
    CovariancePairing.absoluteCovariance μ K (remainder (E n) f) (remainder (E n) f)
  let B : X × X → ℝ≥0∞ := CovariancePairing.absoluteCovariance μ K f f
  have hm n : Measurable (F n) :=
    CovariancePairing.measurable_absoluteCovariance μ hK
      (hf.1.indicator (hE n).compl) (hf.1.indicator (hE n).compl)
  have hb n : F n ≤ᵐ[μ.prod μ] B := by
    apply Filter.Eventually.of_forall
    intro p
    exact mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (abs_remainder_le (E n) f p.1))
      (ENNReal.ofReal_le_ofReal (abs_remainder_le (E n) f p.2))) le_rfl
  have hfin : (∫⁻ p, B p ∂μ.prod μ) ≠ ∞ := by
    rw [CovariancePairing.lintegral_absoluteCovariance μ hK hf.1 hf.1]
    exact hf.2.ne
  have hlim : ∀ᵐ p ∂μ.prod μ, Tendsto (fun n ↦ F n p) atTop (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [hexhaust p.1] with n hn
    simp [F, CovariancePairing.absoluteCovariance, remainder, hn]
  have ht := tendsto_lintegral_of_dominated_convergence B hm hb hfin hlim
  have he n : (∫⁻ p, F n p ∂μ.prod μ) =
      AdmissibleTests.energy μ K (remainder (E n) f) :=
    CovariancePairing.lintegral_absoluteCovariance μ hK
      (hf.1.indicator (hE n).compl) (hf.1.indicator (hE n).compl)
  simp_rw [he] at ht
  simpa only [lintegral_zero] using ht

/-- The actual signed transform norm is controlled by the literal absolute covariance energy. -/
theorem norm_transform_sq_le (f : AdmissibleTests.space μ hK) :
    ‖AdmissiblePotential.transform μ hK f‖ ^ 2 ≤
      (AdmissibleTests.energy μ K f).toReal := by
  have hi := CovariancePairing.integrable_covarianceIntegrand μ hK f.property f.property
  have he : ‖AdmissiblePotential.transform μ hK f‖ ^ 2 =
      ∫ p, CovariancePairing.covarianceIntegrand μ K f f p ∂μ.prod μ := by
    rw [CovariancePairing.norm_transform_sq μ hK]
    exact (integral_prod _ hi).symm
  rw [he]
  calc
    _ ≤ ∫ p, ‖CovariancePairing.covarianceIntegrand μ K f f p‖ ∂μ.prod μ :=
      integral_mono_ae hi hi.norm (Filter.Eventually.of_forall (fun _ ↦ le_abs_self _))
    _ = ∫ p, (CovariancePairing.absoluteCovariance μ K f f p).toReal ∂μ.prod μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      simp only [CovariancePairing.covarianceIntegrand, CovariancePairing.absoluteCovariance,
        norm_mul, Real.norm_eq_abs, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg ENNReal.toReal_nonneg]
    _ = (∫⁻ p, CovariancePairing.absoluteCovariance μ K f f p ∂μ.prod μ).toReal := by
      apply integral_toReal (CovariancePairing.measurable_absoluteCovariance μ hK
        f.property.1 f.property.1).aemeasurable
      apply ae_lt_top (CovariancePairing.measurable_absoluteCovariance μ hK
        f.property.1 f.property.1)
      rw [CovariancePairing.lintegral_absoluteCovariance μ hK f.property.1 f.property.1]
      exact f.property.2.ne
    _ = _ := congrArg ENNReal.toReal
      (CovariancePairing.lintegral_absoluteCovariance μ hK f.property.1 f.property.1)

/-- Vanishing actual cutoff energy gives strong convergence of the actual signed transforms. -/
theorem transform_remainder_tendsto (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    (hexhaust : ∀ x, ∀ᶠ n in atTop, x ∈ E n)
    (f : AdmissibleTests.space μ hK) :
    Tendsto (fun n ↦ AdmissiblePotential.transform μ hK
      ⟨remainder (E n) f, admissible_remainder μ (E n) (hE n) f.property⟩) atTop (𝓝 0) := by
  let T : ℕ → Lp ℝ 2 μ := fun n ↦ AdmissiblePotential.transform μ hK
    ⟨remainder (E n) f, admissible_remainder μ (E n) (hE n) f.property⟩
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (energy_remainder_tendsto μ hK E hE hexhaust f.property)
  simp only [ENNReal.toReal_zero] at he
  have hs : Tendsto (fun n ↦ ‖T n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ norm_transform_sq_le μ hK
      ⟨remainder (E n) f, admissible_remainder μ (E n) (hE n) f.property⟩) he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using ht

section SigmaFinite
omit hK [SFinite μ]
variable [SigmaFinite μ]

/-- Actual finite-measure, bounded-value cutoff of an arbitrary original test. -/
def cutoff (f : X → ℝ) (n : ℕ) : Set X :=
  spanningSets μ n ∩ {x | |f x| ≤ (n : ℝ)}

/-- The cutoffs are genuinely measurable on the original space. -/
theorem measurableSet_cutoff {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    MeasurableSet (cutoff μ f n) :=
  (measurableSet_spanningSets μ n).inter (measurableSet_le hf.norm measurable_const)

/-- Each actual cutoff has finite original measure, with no finite-volume assumption. -/
theorem measure_cutoff_ne_top (f : X → ℝ) (n : ℕ) : μ (cutoff μ f n) ≠ ∞ :=
  ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono inter_subset_left)

/-- Every point eventually belongs to all later bounded finite-measure cutoffs. -/
theorem eventually_mem_cutoff (f : X → ℝ) (x : X) : ∀ᶠ n in atTop, x ∈ cutoff μ f n := by
  obtain ⟨N, hN⟩ := exists_nat_ge |f x|
  filter_upwards [eventually_mem_spanningSets μ x, eventually_ge_atTop N] with n hn hge
  exact ⟨hn, hN.trans (by exact_mod_cast hge)⟩

/-- Cutoff tests remain actual members of the full covariance-finite carrier. -/
theorem admissible_cutoff {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) (n : ℕ) :
    AdmissibleTests.Admissible μ K ((cutoff μ f n).indicator f) := by
  apply AdmissibleTests.admissible_of_abs_le μ (hf.1.indicator (measurableSet_cutoff μ hf.1 n)) hf
  intro x
  by_cases hx : x ∈ cutoff μ f n <;> simp [hx]

/-- Every cutoff test is pointwise bounded by its actual index. -/
theorem cutoff_bound (f : X → ℝ) (n : ℕ) (x : X) :
    |(cutoff μ f n).indicator f x| ≤ (n : ℝ) := by
  by_cases hx : x ∈ cutoff μ f n
  · rw [indicator_of_mem hx]
    exact hx.2
  · simp only [indicator_of_notMem hx, abs_zero, Nat.cast_nonneg]

/-- Every actual bounded finite-measure cutoff belongs to each original Lp class. -/
theorem cutoff_memLp {f : X → ℝ} (hf : Measurable f) (n : ℕ) (p : ℝ≥0∞) :
    MemLp ((cutoff μ f n).indicator f) p μ := by
  have hs := measurableSet_cutoff μ hf n
  have hg := memLp_indicator_const p hs.nullMeasurableSet (n : ℝ)
    (Or.inr (measure_cutoff_ne_top μ f n))
  apply hg.mono' (hf.indicator hs).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ cutoff μ f n
  · simpa only [indicator_of_mem hx, Real.norm_eq_abs, Set.mem_ofPred_eq] using hx.2
  · simp only [indicator_of_notMem hx, norm_zero, le_refl]

include hK
/-- The concrete bounded finite-measure cutoff errors vanish in literal covariance energy. -/
theorem cutoff_energy_tendsto {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) :
    Tendsto (fun n ↦ AdmissibleTests.energy μ K (remainder (cutoff μ f n) f))
      atTop (𝓝 0) :=
  energy_remainder_tendsto μ hK (cutoff μ f) (measurableSet_cutoff μ hf.1)
    (eventually_mem_cutoff μ f) hf

/-- An actual bounded finite-measure cutoff, as a member of the original full test carrier. -/
def cutoffTest (f : AdmissibleTests.space μ hK) (n : ℕ) : AdmissibleTests.space μ hK :=
  ⟨(cutoff μ f n).indicator f, admissible_cutoff μ f.property n⟩

end SigmaFinite

/-- These original bounded finite-measure tests approximate every full admissible signed transform. -/
theorem transform_cutoff_tendsto [SigmaFinite μ] (f : AdmissibleTests.space μ hK) :
    Tendsto (fun n ↦ AdmissiblePotential.transform μ hK (cutoffTest μ hK f n)) atTop
      (𝓝 (AdmissiblePotential.transform μ hK f)) := by
  have ht := (transform_remainder_tendsto μ hK (cutoff μ f)
    (measurableSet_cutoff μ f.property.1) (eventually_mem_cutoff μ f) f).const_sub
      (AdmissiblePotential.transform μ hK f)
  simp only [sub_zero] at ht
  apply ht.congr
  intro n
  rw [← map_sub]
  congr 1
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ cutoff μ f n <;> simp [cutoffTest, remainder, hx]

end BCCK.AdmissibleApproximation
