module

public import BCCK.TimeWeightedCovarianceEnergy

/-! # Original scalar white energy with time-dependent second moments

The spatial measure occurs once: this is genuine white L² energy, not an
order-zero specialization of a pointwise Riesz covariance kernel.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.WhiteScalarMomentEnergy
variable {A Ω X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace X]
  (ν : Measure A) (P : Measure Ω) (μ : Measure X) [SFinite ν] [SFinite P] [SFinite μ]
  (g : A × X → ℝ) (hg : Measurable g)
  (U : (A × Ω) × X → ℝ) (hU : Measurable U)

include hg hU in
omit [SFinite ν] in
/-- Actual scalar product-energy is bounded by the original spatial square energy at each time. -/
theorem energy_le (M : A → ℝ)
    (hsecond : ∀ᵐ a ∂ν, ∀ x,
      (∫⁻ ω, ENNReal.ofReal (U ((a, ω), x) ^ 2) ∂P) ≤ ENNReal.ofReal (M a)) :
    (∫⁻ q : (A × Ω) × X, ENNReal.ofReal (TimeWeightedCovarianceEnergy.weighted g U q ^ 2)
      ∂(ν.prod P).prod μ) ≤
      ∫⁻ a, ENNReal.ofReal (M a) * (∫⁻ x, ENNReal.ofReal (g (a, x) ^ 2) ∂μ) ∂ν := by
  let F : (A × Ω) × X → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (g (q.1.1, q.2) ^ 2) *
    ENNReal.ofReal (U q ^ 2)
  have hm : Measurable F :=
    (((hg.comp (measurable_fst.fst.prodMk measurable_snd)).pow_const 2).ennreal_ofReal).mul
      ((hU.pow_const 2).ennreal_ofReal)
  have he : (fun q ↦ ENNReal.ofReal (TimeWeightedCovarianceEnergy.weighted g U q ^ 2)) = F := by
    funext q
    simp only [TimeWeightedCovarianceEnergy.weighted, F, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
  rw [he, lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hsecond] with a ha
  have hma : Measurable (fun q : Ω × X ↦ F ((a, q.1), q.2)) :=
    hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hma.aemeasurable]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (g (a, x) ^ 2) *
        (∫⁻ ω, ENNReal.ofReal (U ((a, ω), x) ^ 2) ∂P) ∂μ := by
      apply lintegral_congr
      intro x
      change (∫⁻ ω, ENNReal.ofReal (g (a, x) ^ 2) *
        ENNReal.ofReal (U ((a, ω), x) ^ 2) ∂P) = _
      have hmU : Measurable (fun ω ↦ ENNReal.ofReal (U ((a, ω), x) ^ 2)) :=
        ((hU.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).pow_const 2).ennreal_ofReal
      exact lintegral_const_mul _ hmU
    _ ≤ ∫⁻ x, ENNReal.ofReal (g (a, x) ^ 2) * ENNReal.ofReal (M a) ∂μ :=
      lintegral_mono (fun x ↦ mul_le_mul' le_rfl (ha x))
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_comm _ _

end BCCK.WhiteScalarMomentEnergy
