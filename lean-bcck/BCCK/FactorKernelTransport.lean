module
public import BCCK.CovariancePairing

/-! # Full covariance tests under genuine measure-preserving coordinate changes

A measurable equivalence preserving the original measures transports the
literal factor kernel, full absolute covariance class, null quotient and
Hilbert completion. Actual signed-potential realizations commute with the
original scalar L² pullback on every completed class.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FactorKernelTransport
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
  (e : A ≃ᵐ B) (he : MeasurePreserving e μ ν)
  {K : B → B → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

/-- The literal factor pulled back in BOTH coordinates. -/
def kernel (x y : A) : ℝ≥0∞ := K (e x) (e y)

include hK in
/-- The original joint factor remains measurable under the actual coordinate change. -/
theorem measurable_kernel : Measurable (Function.uncurry (kernel e (K := K))) :=
  hK.comp ((e.measurable.comp measurable_fst).prodMk (e.measurable.comp measurable_snd))

omit [SFinite μ] [SFinite ν] in
include he hK in
/-- The extended covariance retains its original value, including infinite values. -/
theorem covariance (x y : A) :
    AdmissibleTests.covariance μ (kernel e (K := K)) x y =
      AdmissibleTests.covariance ν K (e x) (e y) := by
  exact he.lintegral_comp
    ((hK.comp (measurable_id.prodMk measurable_const)).mul
      (hK.comp (measurable_id.prodMk measurable_const)))

omit [SFinite μ] [SFinite ν] in
include he hK in
/-- The original absolute potential commutes with genuine measure transport. -/
theorem absolutePotential {f : B → ℝ} (hf : Measurable f) (x : A) :
    AdmissibleTests.absolutePotential μ (kernel e (K := K)) (fun x ↦ f (e x)) x =
      AdmissibleTests.absolutePotential ν K f (e x) := by
  exact he.lintegral_comp
    ((hK.comp (measurable_const.prodMk measurable_id)).mul hf.norm.ennreal_ofReal)

include he hK in
/-- Full absolute covariance energy is exactly preserved, without a finiteness premise. -/
theorem energy {f : B → ℝ} (hf : Measurable f) :
    AdmissibleTests.energy μ (kernel e (K := K)) (fun x ↦ f (e x)) =
      AdmissibleTests.energy ν K f := by
  have hfe : Measurable (fun x ↦ f (e x)) := by fun_prop
  rw [AdmissibleTests.energy_eq_square μ (measurable_kernel e hK) hfe]
  simp_rw [absolutePotential μ ν e he hK hf]
  rw [he.lintegral_comp ((AdmissibleTests.measurable_absolutePotential ν hK hf).pow_const 2),
    ← AdmissibleTests.energy_eq_square ν hK hf]

omit [SFinite μ] [SFinite ν] in
include he in
/-- The literal signed Bochner potential commutes with the actual coordinate change. -/
theorem potential (f : B → ℝ) (x : A) :
    AdmissiblePotential.potential μ (kernel e (K := K)) (fun x ↦ f (e x)) x =
      AdmissiblePotential.potential ν K f (e x) := by
  exact he.integral_comp' (fun y ↦ (K (e x) y).toReal * f y)
/-- Every original full test gives its actual full pulled-back test. -/
def pullTest (f : AdmissibleTests.space ν hK) :
    AdmissibleTests.space μ (measurable_kernel e hK) :=
  ⟨fun x ↦ (f : B → ℝ) (e x), by
    refine ⟨?_,?_⟩
    · exact f.property.1.comp e.measurable
    · rw [energy μ ν e he hK f.property.1]
      exact f.property.2⟩

/-- Genuine forward and inverse transports give the full original test linear equivalence. -/
def tests : AdmissibleTests.space ν hK ≃ₗ[ℝ]
    AdmissibleTests.space μ (measurable_kernel e hK) where
  toFun := pullTest μ ν e he hK
  invFun f := ⟨fun y ↦ (f : A → ℝ) (e.symm y), by
    refine ⟨f.property.1.comp e.symm.measurable,?_⟩
    have hm : Measurable (fun y ↦ (f : A → ℝ) (e.symm y)) :=
      f.property.1.comp e.symm.measurable
    rw [← energy μ ν e he hK hm]
    simpa only [e.symm_apply_apply] using f.property.2⟩
  left_inv f := by
    apply Subtype.ext
    funext y
    simp only [pullTest, e.apply_symm_apply]
  right_inv f := by
    apply Subtype.ext
    funext x
    simp only [pullTest, e.symm_apply_apply]
  map_add' f g := by
    apply Subtype.ext
    rfl
  map_smul' c f := by
    apply Subtype.ext
    rfl

/-- The actual full-test transform is the original scalar L² pullback. -/
theorem transform_pullTest (f : AdmissibleTests.space ν hK) :
    AdmissiblePotential.transform μ (measurable_kernel e hK) (pullTest μ ν e he hK f) =
      Lp.compMeasurePreservingₗᵢ ℝ e he (AdmissiblePotential.transform ν hK f) := by
  apply Lp.ext
  have ht := AdmissiblePotential.transform_ae_eq μ (measurable_kernel e hK)
    (pullTest μ ν e he hK f)
  have hs := he.quasiMeasurePreserving.ae (AdmissiblePotential.transform_ae_eq ν hK f)
  have hc := Lp.coeFn_compMeasurePreserving (AdmissiblePotential.transform ν hK f) he
  filter_upwards [ht,hs,hc] with x ht hs hc
  change AdmissiblePotential.transform μ (measurable_kernel e hK)
    (pullTest μ ν e he hK f) x =
      Lp.compMeasurePreserving e he (AdmissiblePotential.transform ν hK f) x
  simp only [Function.comp_apply] at hc
  rw [ht,hc,hs]
  exact potential μ ν e he (f : B → ℝ) x

/-- Isometric transport through the SAME original covariance-null quotient and completion. -/
def completed : SobolevCompletion.Hilbert (AdmissiblePotential.transform ν hK) →ₗᵢ[ℝ]
    SobolevCompletion.Hilbert (AdmissiblePotential.transform μ (measurable_kernel e hK)) :=
  PAM.IsometricCompletionTransport.completed
    (E := AdmissibleTests.space ν hK) (F := Lp ℝ 2 ν)
    (H := SobolevCompletion.Hilbert (AdmissiblePotential.transform μ (measurable_kernel e hK)))
    (AdmissiblePotential.transform ν hK)
    ((SobolevCompletion.embed (AdmissiblePotential.transform μ (measurable_kernel e hK))).comp
      (tests μ ν e he hK).toLinearMap) (fun f ↦ by
        change ‖SobolevCompletion.embed (AdmissiblePotential.transform μ (measurable_kernel e hK))
          (pullTest μ ν e he hK f)‖ = ‖AdmissiblePotential.transform ν hK f‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [SobolevCompletion.norm_embed_sq, transform_pullTest, LinearIsometry.norm_map])

/-- Every original full test retains the literal pulled-back original representative. -/
theorem completed_embed (f : AdmissibleTests.space ν hK) :
    completed μ ν e he hK (SobolevCompletion.embed (AdmissiblePotential.transform ν hK) f) =
      SobolevCompletion.embed (AdmissiblePotential.transform μ (measurable_kernel e hK))
        (pullTest μ ν e he hK f) :=
  PAM.IsometricCompletionTransport.completed_mk
    (E := AdmissibleTests.space ν hK) (F := Lp ℝ 2 ν)
    (H := SobolevCompletion.Hilbert (AdmissiblePotential.transform μ (measurable_kernel e hK)))
    _ _ _ f

/-- The actual inverse test transport and full-test density prove onto-ness. -/
theorem surjective_completed : Function.Surjective (completed μ ν e he hK) := by
  let M := (completed μ ν e he hK).toLinearMap.range
  have hM : IsClosed (M : Set (SobolevCompletion.Hilbert
      (AdmissiblePotential.transform μ (measurable_kernel e hK)))) :=
    (completed μ ν e he hK).isometry.isUniformInducing.isComplete_range.isClosed
  intro h
  change h ∈ M
  refine (SobolevCompletion.denseRange_embed
    (AdmissiblePotential.transform μ (measurable_kernel e hK))).induction_on h hM ?_
  intro f
  refine ⟨SobolevCompletion.embed (AdmissiblePotential.transform ν hK)
    ((tests μ ν e he hK).symm f), ?_⟩
  change completed μ ν e he hK
    (SobolevCompletion.embed (AdmissiblePotential.transform ν hK) ((tests μ ν e he hK).symm f)) = _
  rw [completed_embed]
  change SobolevCompletion.embed (AdmissiblePotential.transform μ (measurable_kernel e hK))
    (tests μ ν e he hK ((tests μ ν e he hK).symm f)) = _
  rw [LinearEquiv.apply_symm_apply]

/-- The genuine onto isometry between the two original full covariance completions. -/
def equivalence : SobolevCompletion.Hilbert (AdmissiblePotential.transform ν hK) ≃ₗᵢ[ℝ]
    SobolevCompletion.Hilbert (AdmissiblePotential.transform μ (measurable_kernel e hK)) :=
  LinearIsometryEquiv.ofSurjective (completed μ ν e he hK) (surjective_completed μ ν e he hK)

/-- Extended original realizations commute on EVERY completed covariance class. -/
theorem physical_completed (h : SobolevCompletion.Hilbert (AdmissiblePotential.transform ν hK)) :
    SobolevCompletion.realization (AdmissiblePotential.transform μ (measurable_kernel e hK))
      (completed μ ν e he hK h) =
      Lp.compMeasurePreservingₗᵢ ℝ e he
        (SobolevCompletion.realization (AdmissiblePotential.transform ν hK) h) := by
  refine (SobolevCompletion.denseRange_embed (AdmissiblePotential.transform ν hK)).induction_on h
    (isClosed_eq ((SobolevCompletion.realization
      (AdmissiblePotential.transform μ (measurable_kernel e hK))).continuous.comp
        (completed μ ν e he hK).continuous)
      ((Lp.compMeasurePreservingₗᵢ ℝ e he).continuous.comp
        (SobolevCompletion.realization (AdmissiblePotential.transform ν hK)).continuous)) ?_
  intro f
  rw [completed_embed, SobolevCompletion.realization_embed, SobolevCompletion.realization_embed]
  exact transform_pullTest μ ν e he hK f
end BCCK.FactorKernelTransport
