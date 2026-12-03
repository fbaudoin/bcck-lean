module
public import BCCK.RandomCovarianceEnergy

/-! # Genuine deterministic source covariance weights on time and two spatial variables -/
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.ColoredDeterministicWeight

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) [SFinite ν] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (G : A × X → ℝ) (hG : Measurable G)

local notation "ρ" => (ν.prod (μ.prod μ))

/-- The full source extended covariance weight, retaining its singular kernel. -/
def extended (q : A × (X × X)) : ℝ≥0∞ :=
  CovariancePairing.absoluteCovariance μ K (fun y ↦ G (q.1,y)) (fun y ↦ G (q.1,y)) q.2

include hG hK in
/-- The actual covariance weight is jointly measurable. -/
theorem measurable_extended : Measurable (extended (K := K) μ G) :=
  ((((hG.comp (measurable_fst.prodMk measurable_snd.fst)).norm.ennreal_ofReal).mul
    ((hG.comp (measurable_fst.prodMk measurable_snd.snd)).norm.ennreal_ofReal))).mul
    ((AdmissibleTests.measurable_covariance μ hK).comp measurable_snd)

include hG hK in
omit [SFinite ν] in
/-- Tonelli identifies the exact source full energy with the total extended weight. -/
theorem lintegral_extended :
    (∫⁻ q, extended (K := K) μ G q ∂ρ) = AdmissibleJointFields.energy ν μ (K := K) G := by
  rw [lintegral_prod _ (measurable_extended μ hK G hG).aemeasurable]
  apply lintegral_congr
  intro a
  exact CovariancePairing.lintegral_absoluteCovariance μ hK
    (hG.comp (measurable_const.prodMk measurable_id)) (hG.comp (measurable_const.prodMk measurable_id))

/-- The measurable real representative of the full weighted extended integrand. -/
def weight (q : A × (X × X)) : ℝ := (extended (K := K) μ G q).toReal

include hG hK in
omit [SFinite ν] in
/-- Finiteness of the full source energy gives an actually integrable real weight. -/
theorem integrable_weight (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    Integrable (weight (K := K) μ G) ρ :=
  integrable_toReal_of_lintegral_ne_top (measurable_extended μ hK G hG).aemeasurable
    ((lintegral_extended ν μ hK G hG).trans_ne hfin.ne)

include hG hK in
omit [SFinite ν] in
/-- The real weight retains the exact full deterministic source energy. -/
theorem integral_weight (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    (∫ q, weight (K := K) μ G q ∂ρ) = (AdmissibleJointFields.energy ν μ (K := K) G).toReal := by
  change (∫ q, (extended (K := K) μ G q).toReal ∂ρ) = _
  rw [integral_toReal (measurable_extended μ hK G hG).aemeasurable
    (ae_lt_top (measurable_extended μ hK G hG) ((lintegral_extended ν μ hK G hG).trans_ne hfin.ne)),
    lintegral_extended ν μ hK G hG]

end BCCK.ColoredDeterministicWeight
