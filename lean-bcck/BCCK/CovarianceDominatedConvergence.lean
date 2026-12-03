module
public import BCCK.AdmissibleApproximation
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Dominated convergence in the actual full-test covariance norm

The literal covariance, including infinite diagonal values, defines a genuine
weighted pair measure. Dominated convergence on that measure proves energy
and signed-potential convergence without an invalid pointwise 0 times infinity
limit or any bounded-kernel hypothesis.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.CovarianceDominatedConvergence
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

/-- The literal extended covariance is absorbed into its actual original pair measure. -/
def pairMeasure : Measure (X × X) :=
  (μ.prod μ).withDensity (Function.uncurry (AdmissibleTests.covariance μ K))

include hK

/-- Original absolute covariance energy is exactly the weighted pair integral. -/
theorem energy_eq_weighted {f : X → ℝ} (hf : Measurable f) :
    AdmissibleTests.energy μ K f = ∫⁻ q : X × X,
      ENNReal.ofReal |f q.1| * ENNReal.ofReal |f q.2| ∂pairMeasure μ (K := K) := by
  have hm : Measurable (fun q : X × X ↦
      ENNReal.ofReal |f q.1| * ENNReal.ofReal |f q.2|) := by
    convert (((hf.norm.ennreal_ofReal).comp measurable_fst).mul
      ((hf.norm.ennreal_ofReal).comp measurable_snd)) using 1
    funext q
    simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs]
  rw [pairMeasure, lintegral_withDensity_eq_lintegral_mul _
    (AdmissibleTests.measurable_covariance μ hK) hm]
  change AdmissibleTests.energy μ K f = ∫⁻ q,
    AdmissibleTests.covariance μ K q.1 q.2 *
      (ENNReal.ofReal |f q.1| * ENNReal.ofReal |f q.2|) ∂μ.prod μ
  simp_rw [mul_comm (AdmissibleTests.covariance μ K _ _)]
  exact (CovariancePairing.lintegral_absoluteCovariance μ hK hf hf).symm

/-- An actual full admissible dominator gives vanishing covariance energy. -/
theorem energy_tendsto_zero (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n))
    {g : X → ℝ} (hg : AdmissibleTests.Admissible μ K g)
    (hbound : ∀ n x, |f n x| ≤ |g x|)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ AdmissibleTests.energy μ K (f n)) atTop (𝓝 0) := by
  let F : ℕ → X × X → ℝ≥0∞ := fun n q ↦
    ENNReal.ofReal |f n q.1| * ENNReal.ofReal |f n q.2|
  let B : X × X → ℝ≥0∞ := fun q ↦ ENNReal.ofReal |g q.1| * ENNReal.ofReal |g q.2|
  have hm n : Measurable (F n) :=
    (((hf n).norm.ennreal_ofReal).comp measurable_fst).mul
      (((hf n).norm.ennreal_ofReal).comp measurable_snd)
  have hb n : F n ≤ᵐ[pairMeasure μ (K := K)] B := by
    apply Filter.Eventually.of_forall
    intro q
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hbound n q.1))
      (ENNReal.ofReal_le_ofReal (hbound n q.2))
  have hfin : (∫⁻ q, B q ∂pairMeasure μ (K := K)) ≠ ∞ := by
    rw [← energy_eq_weighted μ hK hg.1]
    exact hg.2.ne
  have hl : ∀ᵐ q ∂pairMeasure μ (K := K), Tendsto (fun n ↦ F n q) atTop (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro q
    have ha := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
      (by simpa only [abs_zero] using (hlim q.1).abs)
    have hc := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
      (by simpa only [abs_zero] using (hlim q.2).abs)
    simpa only [F, Function.comp_def, abs_zero, ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.mul ha (by simp) hc (by simp)
  have ht := tendsto_lintegral_of_dominated_convergence B hm hb hfin hl
  have he n := energy_eq_weighted μ hK (hf n)
  simp only [F] at ht
  simp only [he]
  simpa only [lintegral_zero] using ht

/-- The SAME actual signed-potential transform then converges strongly to zero. -/
theorem transform_tendsto_zero (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n))
    {g : X → ℝ} (hg : AdmissibleTests.Admissible μ K g)
    (hbound : ∀ n x, |f n x| ≤ |g x|)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ AdmissiblePotential.transform μ hK
      ⟨f n, AdmissibleTests.admissible_of_abs_le μ (hf n) hg (hbound n)⟩) atTop (𝓝 0) := by
  let T : ℕ → Lp ℝ 2 μ := fun n ↦ AdmissiblePotential.transform μ hK
    ⟨f n, AdmissibleTests.admissible_of_abs_le μ (hf n) hg (hbound n)⟩
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (energy_tendsto_zero μ hK f hf hg hbound hlim)
  simp only [ENNReal.toReal_zero] at he
  have hs : Tendsto (fun n ↦ ‖T n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ AdmissibleApproximation.norm_transform_sq_le μ hK
      ⟨f n, AdmissibleTests.admissible_of_abs_le μ (hf n) hg (hbound n)⟩) he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using ht
end BCCK.CovarianceDominatedConvergence
