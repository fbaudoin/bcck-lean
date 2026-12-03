module
public import BCCK.JointCovarianceEnergy
public import Mathlib.MeasureTheory.Integral.Prod
/-! # Actual signed-potential Fubini from absolute raw spatial integration

A full admissible target test and exact integration of absolute raw sections
prove weighted product integrability. Genuine Fubini then commutes the actual
signed potential with spatial integration. The kernel remains ENNReal-valued;
its real weighted realization retains the infinity-times-zero conventions.
The joint parameter result proves measurable product-a.e. identities, rather
than upgrading iterated a.e. statements without a measurability justification.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.PotentialSpatialIntegral
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) (μ : Measure X) [SFinite ν] [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  {Φ : A × X → ℝ} (hΦ : Measurable Φ) {ψ : X → ℝ}
  (hψ : AdmissibleTests.Admissible μ K ψ)
  (hrow : ∀ u, Integrable (fun a ↦ Φ (a,u)) ν)
  (habs : ∀ u, (∫ a, |Φ (a,u)| ∂ν) = |ψ u|)

include hK hΦ hψ hrow habs in
/-- Full target admissibility and the absolute raw identity imply weighted integrability. -/
theorem integrable_weighted : ∀ᵐ v ∂μ,
    Integrable (fun q : A × X ↦ (K v q.2).toReal * Φ q) (ν.prod μ) := by
  filter_upwards [AdmissiblePotential.integrable_row_ae μ hK hψ] with v hv
  have hm : Measurable (fun q : A × X ↦ (K v q.2).toReal * Φ q) :=
    ((hK.comp (measurable_const.prodMk measurable_snd)).ennreal_toReal).mul hΦ
  have hnorm (u : X) :
      (∫ a, ‖(K v u).toReal * Φ (a,u)‖ ∂ν) = (K v u).toReal * |ψ u| := by
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [integral_const_mul, habs]
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro u
    simpa only using (hrow u).const_mul (K v u).toReal
  · have hn : Integrable (fun u ↦ (K v u).toReal * |ψ u|) μ := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hv.norm
    simpa only [hnorm] using hn

include hK hΦ hψ hrow habs in
/-- Genuine product Fubini identifies the signed potentials and their integrable sections. -/
theorem potential_integral (hsigned : ∀ u, (∫ a, Φ (a,u) ∂ν) = ψ u) :
    ∀ᵐ v ∂μ,
      Integrable (fun a ↦ AdmissiblePotential.potential μ K (fun u ↦ Φ (a,u)) v) ν ∧
      (∫ a, AdmissiblePotential.potential μ K (fun u ↦ Φ (a,u)) v ∂ν) =
        AdmissiblePotential.potential μ K ψ v := by
  filter_upwards [integrable_weighted ν μ hK hΦ hψ hrow habs] with v hv
  refine ⟨hv.integral_prod_left, ?_⟩
  change (∫ a, ∫ u, (K v u).toReal * Φ (a,u) ∂μ ∂ν) = _
  rw [integral_integral_swap hv]
  unfold AdmissiblePotential.potential
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  dsimp only
  rw [integral_const_mul, hsigned]
section Joint
variable {B : Type*} [MeasurableSpace B] (ρ : Measure B)

/-- The literal signed potential of each raw parameter section. -/
def jointPotential (F : A × (B × X) → ℝ) (q : A × (B × X)) : ℝ :=
  AdmissiblePotential.potential μ K (fun u ↦ F (q.1,(q.2.1,u))) q.2.2

include hK in
/-- Joint raw measurability gives joint signed-potential measurability. -/
theorem measurable_jointPotential {F : A × (B × X) → ℝ} (hF : Measurable F) :
    Measurable (jointPotential μ (K := K) F) := by
  have hm : Measurable (fun q : (A × (B × X)) × X ↦
      (K q.1.2.2 q.2).toReal * F (q.1.1,(q.1.2.1,q.2))) :=
    ((hK.comp (measurable_fst.snd.snd.prodMk measurable_snd)).ennreal_toReal).mul
      (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

include hK in
/-- Measurable integrability and equality predicates yield the genuine product-a.e. identity. -/
theorem joint_integral {F : A × (B × X) → ℝ} (hF : Measurable F)
    {G : B × X → ℝ} (hG : Measurable G)
    (hGa : ∀ᵐ t ∂ρ, AdmissibleTests.Admissible μ K (fun u ↦ G (t,u)))
    (hFr : ∀ t u, Integrable (fun a ↦ F (a,(t,u))) ν)
    (hFa : ∀ t u, (∫ a, |F (a,(t,u))| ∂ν) = |G (t,u)|)
    (hFs : ∀ t u, (∫ a, F (a,(t,u)) ∂ν) = G (t,u)) :
    ∀ᵐ q ∂ρ.prod μ,
      Integrable (fun a ↦ jointPotential μ (K := K) F (a,q)) ν ∧
      (∫ a, jointPotential μ (K := K) F (a,q) ∂ν) =
        AdmissibleJointFields.physical μ (K := K) G q := by
  have hm := measurable_jointPotential μ hK hF
  have hi : MeasurableSet {q : B × X |
      Integrable (fun a ↦ jointPotential μ (K := K) F (a,q)) ν} :=
    measurableSet_integrable (hm.comp measurable_swap).stronglyMeasurable
  have hgp : Measurable (AdmissibleJointFields.physical μ (K := K) G) := by
    have h : Measurable (fun q : (B × X) × X ↦
        (K q.1.2 q.2).toReal * G (q.1.1,q.2)) :=
      ((hK.comp (measurable_fst.snd.prodMk measurable_snd)).ennreal_toReal).mul
        (hG.comp (measurable_fst.fst.prodMk measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have he : MeasurableSet {q : B × X |
      (∫ a, jointPotential μ (K := K) F (a,q) ∂ν) =
        AdmissibleJointFields.physical μ (K := K) G q} :=
    measurableSet_eq_fun hm.stronglyMeasurable.integral_prod_left'.measurable
      hgp
  apply (Measure.ae_prod_iff_ae_ae (hi.inter he)).mpr
  filter_upwards [hGa] with t ht
  have hFt : Measurable (fun q : A × X ↦ F (q.1,(t,q.2))) :=
    hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact potential_integral ν μ hK hFt ht (hFr t) (hFa t) (hFs t)
end Joint
end BCCK.PotentialSpatialIntegral
