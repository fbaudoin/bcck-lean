module

public import BCCK.AdmissiblePotential
public import BCCK.SobolevCompletion
public import Mathlib.Basic.Sign.Basic

/-! # The actual covariance pairing on the full admissible-test class

All covariance energies and kernel integrals are literal integrals. Infinite
kernel values retain their extended-real weighted convention before passage
to real signed integrands. Riesz convolution and spectral identification are
separate analytic applications, not hypotheses silently supplied here.
-/

@[expose] public section
open MeasureTheory SignType
open scoped ENNReal
noncomputable section

namespace BCCK.CovariancePairing

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞}

/-- The absolute mixed covariance integral on the original test functions. -/
def mixedEnergy (K : X → X → ℝ≥0∞) (f g : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ z, ENNReal.ofReal |f y| * ENNReal.ofReal |g z| *
    AdmissibleTests.covariance μ K y z ∂μ ∂μ

/-- Mixed absolute covariance is finite for every pair of full admissible tests. -/
theorem mixedEnergy_lt_top (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : AdmissibleTests.Admissible μ K f)
    (hg : AdmissibleTests.Admissible μ K g) : mixedEnergy μ K f g < ⊤ := by
  let F : X → ℝ := fun x ↦ |f x| + |g x|
  have hfa : AdmissibleTests.Admissible μ K (fun x ↦ |f x|) :=
    AdmissibleTests.admissible_of_abs_le μ (measurable_norm.comp hf.1) hf
      (fun x ↦ by simp)
  have hga : AdmissibleTests.Admissible μ K (fun x ↦ |g x|) :=
    AdmissibleTests.admissible_of_abs_le μ (measurable_norm.comp hg.1) hg
      (fun x ↦ by simp)
  have hF : AdmissibleTests.energy μ K F < ⊤ :=
    AdmissibleTests.energy_add_lt_top μ hK hfa.1 hga.1 hfa.2 hga.2
  apply lt_of_le_of_lt _ hF
  apply lintegral_mono
  intro y
  apply lintegral_mono
  intro z
  dsimp only
  apply mul_le_mul_left
  apply mul_le_mul _ _ bot_le bot_le
  · apply ENNReal.ofReal_le_ofReal
    dsimp [F]
    rw [abs_of_nonneg (show 0 ≤ |f y| + |g y| from
      add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · apply ENNReal.ofReal_le_ofReal
    dsimp [F]
    rw [abs_of_nonneg (show 0 ≤ |f z| + |g z| from
      add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- The genuine nonnegative triple-integrand, before any real representative is taken. -/
def absoluteTriple (K : X → X → ℝ≥0∞) (f g : X → ℝ) (p : (X × X) × X) : ℝ≥0∞ :=
  (K p.2 p.1.1 * ENNReal.ofReal |f p.1.1|) *
    (K p.2 p.1.2 * ENNReal.ofReal |g p.1.2|)

/-- The triple-integrand is jointly measurable without excluding infinite kernel entries. -/
theorem measurable_absoluteTriple (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (absoluteTriple K f g) :=
  ((hK.comp (measurable_snd.prodMk measurable_fst.fst)).mul
    ((measurable_norm.comp hf).ennreal_ofReal.comp measurable_fst.fst)).mul
    ((hK.comp (measurable_snd.prodMk measurable_fst.snd)).mul
      ((measurable_norm.comp hg).ennreal_ofReal.comp measurable_fst.snd))

omit [SFinite μ] in
/-- Integrating the actual weighted factors recovers the weighted covariance, including ∞. -/
theorem lintegral_absoluteTriple_row (hK : Measurable (Function.uncurry K))
    (f g : X → ℝ) (y z : X) :
    (∫⁻ x, absoluteTriple K f g ((y, z), x) ∂μ) =
      ENNReal.ofReal |f y| * ENNReal.ofReal |g z| *
        AdmissibleTests.covariance μ K y z := by
  simp_rw [absoluteTriple, show ∀ x,
      K x y * ENNReal.ofReal |f y| * (K x z * ENNReal.ofReal |g z|) =
      (ENNReal.ofReal |f y| * ENNReal.ofReal |g z|) * (K x y * K x z) by
    intro x; ring]
  exact lintegral_const_mul _ ((hK.comp (measurable_id.prodMk measurable_const)).mul
    (hK.comp (measurable_id.prodMk measurable_const)))

/-- The actual triple integral is exactly the absolute mixed covariance energy. -/
theorem lintegral_absoluteTriple (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, absoluteTriple K f g p ∂(μ.prod μ).prod μ) = mixedEnergy μ K f g := by
  rw [lintegral_prod _ (measurable_absoluteTriple hK hf hg).aemeasurable]
  simp_rw [lintegral_absoluteTriple_row μ hK]
  exact lintegral_prod _ (((measurable_norm.comp hf).ennreal_ofReal.comp measurable_fst).mul
    ((measurable_norm.comp hg).ennreal_ofReal.comp measurable_snd) |>.mul
      (AdmissibleTests.measurable_covariance μ hK)).aemeasurable

/-- The actual real signed triple-integrand used by Fubini. -/
def signedTriple (K : X → X → ℝ≥0∞) (f g : X → ℝ) (p : (X × X) × X) : ℝ :=
  ((K p.2 p.1.1).toReal * f p.1.1) * ((K p.2 p.1.2).toReal * g p.1.2)

/-- Joint measurability of the signed triple-integrand. -/
theorem measurable_signedTriple (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (signedTriple K f g) :=
  ((hK.comp (measurable_snd.prodMk measurable_fst.fst)).ennreal_toReal.mul
    (hf.comp measurable_fst.fst)).mul
    ((hK.comp (measurable_snd.prodMk measurable_fst.snd)).ennreal_toReal.mul
      (hg.comp measurable_fst.snd))

omit [MeasurableSpace X] in
/-- The triple absolute norm is the real representative of the actual weighted ENNReal product. -/
theorem norm_signedTriple (f g : X → ℝ) (p : (X × X) × X) :
    ‖signedTriple K f g p‖ = (absoluteTriple K f g p).toReal := by
  simp only [signedTriple, norm_mul, AdmissiblePotential.norm_integrand f,
    AdmissiblePotential.norm_integrand g, absoluteTriple, ENNReal.toReal_mul]

/-- Full admissibility proves actual signed triple-integrability for Fubini. -/
theorem integrable_signedTriple (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : AdmissibleTests.Admissible μ K f)
    (hg : AdmissibleTests.Admissible μ K g) :
    Integrable (signedTriple K f g) ((μ.prod μ).prod μ) := by
  have hi := integrable_toReal_of_lintegral_ne_top
    (measurable_absoluteTriple hK hf.1 hg.1).aemeasurable
    ((lintegral_absoluteTriple μ hK hf.1 hg.1) ▸ (mixedEnergy_lt_top μ hK hf hg)).ne
  have hn : Integrable (fun p ↦ ‖signedTriple K f g p‖) ((μ.prod μ).prod μ) := by
    simpa only [norm_signedTriple] using hi
  exact (integrable_norm_iff
    (measurable_signedTriple hK hf.1 hg.1).aestronglyMeasurable).mp hn

omit [MeasurableSpace X] in
/-- Signs recover the actual signed factors from the weighted nonnegative triple product. -/
theorem signedTriple_eq_sign (f g : X → ℝ) (p : (X × X) × X) :
    signedTriple K f g p =
      ((sign (f p.1.1) : ℝ) * (sign (g p.1.2) : ℝ)) * (absoluteTriple K f g p).toReal := by
  simp only [signedTriple, absoluteTriple, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  calc
    _ = (K p.2 p.1.1).toReal * (K p.2 p.1.2).toReal *
        ((sign (f p.1.1) * |f p.1.1|) * (sign (g p.1.2) * |g p.1.2|)) := by
      simp only [sign_mul_abs]
      ring
    _ = _ := by ring

/-- The literal real signed covariance integrand, without replacing infinite C by a bound. -/
def covarianceIntegrand (K : X → X → ℝ≥0∞) (f g : X → ℝ) (p : X × X) : ℝ :=
  f p.1 * g p.2 * (AdmissibleTests.covariance μ K p.1 p.2).toReal

/-- The actual weighted covariance, before taking its finite real representative. -/
def absoluteCovariance (K : X → X → ℝ≥0∞) (f g : X → ℝ) (p : X × X) : ℝ≥0∞ :=
  ENNReal.ofReal |f p.1| * ENNReal.ofReal |g p.2| *
    AdmissibleTests.covariance μ K p.1 p.2

/-- Joint measurability of the weighted extended-real covariance. -/
theorem measurable_absoluteCovariance (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (absoluteCovariance μ K f g) :=
  (((measurable_norm.comp hf).ennreal_ofReal.comp measurable_fst).mul
    ((measurable_norm.comp hg).ennreal_ofReal.comp measurable_snd)).mul
    (AdmissibleTests.measurable_covariance μ hK)

/-- The product-space lower integral is the exact iterated absolute covariance energy. -/
theorem lintegral_absoluteCovariance (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, absoluteCovariance μ K f g p ∂μ.prod μ) = mixedEnergy μ K f g :=
  lintegral_prod _ (measurable_absoluteCovariance μ hK hf hg).aemeasurable

/-- Full admissibility proves absolute integrability of the literal signed covariance. -/
theorem integrable_covarianceIntegrand (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : AdmissibleTests.Admissible μ K f)
    (hg : AdmissibleTests.Admissible μ K g) :
    Integrable (covarianceIntegrand μ K f g) (μ.prod μ) := by
  have hi := integrable_toReal_of_lintegral_ne_top
    (measurable_absoluteCovariance μ hK hf.1 hg.1).aemeasurable
    ((lintegral_absoluteCovariance μ hK hf.1 hg.1) ▸ (mixedEnergy_lt_top μ hK hf hg)).ne
  have hn : Integrable (fun p ↦ ‖covarianceIntegrand μ K f g p‖) (μ.prod μ) := by
    convert hi using 1
    funext p
    simp only [covarianceIntegrand, absoluteCovariance, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), norm_mul, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
  apply (integrable_norm_iff ?_).mp hn
  exact ((hf.1.comp measurable_fst).mul (hg.1.comp measurable_snd) |>.mul
    (AdmissibleTests.measurable_covariance μ hK).ennreal_toReal).aestronglyMeasurable

omit [SFinite μ] in
/-- A finite weighted row gives its exact signed covariance integral, even when C is infinite. -/
theorem integral_signedTriple_row (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (p : X × X)
    (hp : (∫⁻ x, absoluteTriple K f g (p, x) ∂μ) < ⊤) :
    (∫ x, signedTriple K f g (p, x) ∂μ) = covarianceIntegrand μ K f g p := by
  simp_rw [signedTriple_eq_sign]
  rw [integral_const_mul]
  have hm : Measurable (fun x ↦ absoluteTriple K f g (p, x)) :=
    (measurable_absoluteTriple hK hf hg).comp (measurable_const.prodMk measurable_id)
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hp.ne),
    lintegral_absoluteTriple_row μ hK]
  simp only [covarianceIntegrand, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  calc
    _ = ((sign (f p.1) * |f p.1|) * (sign (g p.2) * |g p.2|)) *
        (AdmissibleTests.covariance μ K p.1 p.2).toReal := by ring
    _ = _ := by simp only [sign_mul_abs]

/-- The signed triple's spatial rows identify the covariance almost everywhere. -/
theorem integral_signedTriple_row_ae (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : AdmissibleTests.Admissible μ K f)
    (hg : AdmissibleTests.Admissible μ K g) :
    (fun p ↦ ∫ x, signedTriple K f g (p, x) ∂μ) =ᵐ[μ.prod μ]
      covarianceIntegrand μ K f g := by
  have hm := (measurable_absoluteTriple hK hf.1 hg.1).lintegral_prod_right' (ν := μ)
  have hi : (∫⁻ p, ∫⁻ x, absoluteTriple K f g (p, x) ∂μ ∂μ.prod μ) < ⊤ := by
    rw [← lintegral_prod _ (measurable_absoluteTriple hK hf.1 hg.1).aemeasurable,
      lintegral_absoluteTriple μ hK hf.1 hg.1]
    exact mixedEnergy_lt_top μ hK hf hg
  filter_upwards [ae_lt_top hm hi.ne] with p hp
  exact integral_signedTriple_row μ hK hf.1 hg.1 p hp

/-- Fubini identifies the actual product of signed potentials with the literal covariance. -/
theorem integral_potential_mul (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : AdmissibleTests.Admissible μ K f)
    (hg : AdmissibleTests.Admissible μ K g) :
    (∫ x, AdmissiblePotential.potential μ K f x * AdmissiblePotential.potential μ K g x ∂μ) =
      ∫ y, ∫ z, f y * g z * (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ := by
  calc
    _ = ∫ x, ∫ p, signedTriple K f g (p, x) ∂μ.prod μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      exact (integral_prod_mul (fun y ↦ (K x y).toReal * f y)
        (fun z ↦ (K x z).toReal * g z)).symm
    _ = ∫ p, ∫ x, signedTriple K f g (p, x) ∂μ ∂μ.prod μ :=
      (integral_integral_swap
        (f := fun (p : X × X) (x : X) ↦ signedTriple K f g (p, x))
        (integrable_signedTriple μ hK hf hg)).symm
    _ = ∫ p, covarianceIntegrand μ K f g p ∂μ.prod μ :=
      integral_congr_ae (integral_signedTriple_row_ae μ hK hf hg)
    _ = _ := integral_prod _ (integrable_covarianceIntegrand μ hK hf hg)

/-- The actual linear L² transform has precisely the manuscript's covariance pairing. -/
theorem inner_transform (hK : Measurable (Function.uncurry K))
    (f g : AdmissibleTests.space μ hK) :
    inner ℝ (AdmissiblePotential.transform μ hK f) (AdmissiblePotential.transform μ hK g) =
      ∫ y, ∫ z, (f : X → ℝ) y * (g : X → ℝ) z *
        (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, AdmissiblePotential.potential μ K f x *
        AdmissiblePotential.potential μ K g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [AdmissiblePotential.transform_ae_eq μ hK f,
        AdmissiblePotential.transform_ae_eq μ hK g] with x hxf hxg
      simp only [hxf, hxg, RCLike.inner_apply, conj_trivial]
      ring
    _ = _ := integral_potential_mul μ hK f.property g.property

/-- The squared norm of the actual transform is exactly its signed covariance quadratic form. -/
theorem norm_transform_sq (hK : Measurable (Function.uncurry K))
    (f : AdmissibleTests.space μ hK) :
    ‖AdmissiblePotential.transform μ hK f‖ ^ 2 =
      ∫ y, ∫ z, (f : X → ℝ) y * (f : X → ℝ) z *
        (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_transform]

/-- The literal covariance quadratic form is nonnegative on every admissible test. -/
theorem quadratic_nonneg (hK : Measurable (Function.uncurry K))
    (f : AdmissibleTests.space μ hK) :
    0 ≤ ∫ y, ∫ z, (f : X → ℝ) y * (f : X → ℝ) z *
      (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ := by
  rw [← norm_transform_sq μ hK f]
  exact sq_nonneg _

/-- The actual covariance completion preserves the literal double-integral pairing on tests. -/
theorem inner_embed_covariance (hK : Measurable (Function.uncurry K))
    (f g : AdmissibleTests.space μ hK) :
    inner ℝ (SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f)
      (SobolevCompletion.embed (AdmissiblePotential.transform μ hK) g) =
      ∫ y, ∫ z, (f : X → ℝ) y * (g : X → ℝ) z *
        (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ := by
  rw [SobolevCompletion.inner_embed, inner_transform]

/-- Covariance-null differences are exactly the identifications in the actual completion. -/
theorem embed_eq_iff_covariance_null (hK : Measurable (Function.uncurry K))
    (f g : AdmissibleTests.space μ hK) :
    SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f =
        SobolevCompletion.embed (AdmissiblePotential.transform μ hK) g ↔
      (∫ y, ∫ z, ((f - g : AdmissibleTests.space μ hK) : X → ℝ) y *
        ((f - g : AdmissibleTests.space μ hK) : X → ℝ) z *
        (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ) = 0 := by
  rw [SobolevCompletion.embed_eq_embed_iff, norm_transform_sq]

end BCCK.CovariancePairing
