module
public import BCCK.AdmissibleJointFields
public import BCCK.JointCovarianceTests
public import BCCK.ExtendedCovarianceEnergy

/-! Exact mixed covariance for nonnegative original temporal tests. -/

@[expose] public section
open Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.PositiveMixedCovariance

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

omit [MeasurableSpace A] [SFinite μ] in
def potential (F : A × X → ℝ) (q : A × X) : ℝ≥0∞ :=
  AdmissibleTests.absolutePotential μ K (fun z ↦ F (q.1,z)) q.2

include hK

theorem measurable_potential {F : A × X → ℝ} (hF : Measurable F) :
    Measurable (potential μ (K := K) F) := by
  have hm : Measurable (fun q : (A × X) × X ↦
      K q.1.2 q.2 * ENNReal.ofReal |F (q.1.1,q.2)|) :=
    (hK.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      ((measurable_norm.comp (hF.comp (measurable_fst.fst.prodMk measurable_snd))).ennreal_ofReal)
  exact hm.lintegral_prod_right'

def mixed (F G : A × X → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, potential μ (K := K) F q * potential μ (K := K) G q ∂ν.prod μ

theorem self_eq_energy {F : A × X → ℝ} (hF : Measurable F) :
    mixed ν μ (K := K) F F = AdmissibleJointFields.energy ν μ (K := K) F := by
  unfold mixed AdmissibleJointFields.energy
  have hW : Measurable (fun q ↦ potential μ (K := K) F q * potential μ (K := K) F q) :=
    (measurable_potential μ hK hF).mul (measurable_potential μ hK hF)
  rw [lintegral_prod _ hW.aemeasurable]
  apply lintegral_congr
  intro a
  unfold potential
  have hm : Measurable (fun z : X ↦ F (a,z)) := hF.comp (measurable_const.prodMk measurable_id)
  simpa only [pow_two] using (AdmissibleTests.energy_eq_square μ hK hm).symm

theorem mixed_lt_top {F G : A × X → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hf : AdmissibleJointFields.energy ν μ (K := K) F < ⊤)
    (hg : AdmissibleJointFields.energy ν μ (K := K) G < ⊤) :
    mixed ν μ (K := K) F G < ⊤ := by
  rw [← self_eq_energy ν μ hK hF] at hf
  rw [← self_eq_energy ν μ hK hG] at hg
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.mpr ⟨hf,hg⟩)
  unfold mixed
  have hW : Measurable (fun q ↦ potential μ (K := K) F q * potential μ (K := K) F q) :=
    (measurable_potential μ hK hF).mul (measurable_potential μ hK hF)
  rw [← lintegral_add_left hW]
  apply lintegral_mono
  intro q
  rcases le_total (potential μ (K := K) F q) (potential μ (K := K) G q) with h | h
  · exact (mul_le_mul' h (le_rfl : potential μ (K := K) G q ≤ _)).trans le_add_self
  · exact (mul_le_mul' (le_rfl : potential μ (K := K) F q ≤ _) h).trans le_self_add

omit [SFinite μ] in
theorem potential_add_of_nonneg {F G : A × X → ℝ} (hF : Measurable F)
    (hFn : ∀ q, 0 ≤ F q) (hGn : ∀ q, 0 ≤ G q) (q : A × X) :
    potential μ (K := K) (F+G) q =
      potential μ (K := K) F q + potential μ (K := K) G q := by
  simp only [potential, AdmissibleTests.absolutePotential, Pi.add_apply,
    abs_of_nonneg (hFn _), abs_of_nonneg (hGn _), abs_of_nonneg (add_nonneg (hFn _) (hGn _)),
    ENNReal.ofReal_add (hFn _) (hGn _), mul_add]
  apply lintegral_add_left
  exact (hK.comp (measurable_const.prodMk measurable_id)).mul
    ((hF.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)

theorem energy_add_of_nonneg {F G : A × X → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFn : ∀ q, 0 ≤ F q) (hGn : ∀ q, 0 ≤ G q) :
    AdmissibleJointFields.energy ν μ (K := K) (F+G) =
      AdmissibleJointFields.energy ν μ (K := K) F +
        AdmissibleJointFields.energy ν μ (K := K) G +
        2 * mixed ν μ (K := K) F G := by
  rw [← self_eq_energy ν μ hK (hF.add hG), ← self_eq_energy ν μ hK hF,
    ← self_eq_energy ν μ hK hG]
  unfold mixed
  simp_rw [potential_add_of_nonneg μ hK hF hFn hGn]
  let P := potential μ (K := K) F
  let Q := potential μ (K := K) G
  have hP : Measurable (fun q ↦ P q * P q) :=
    (measurable_potential μ hK hF).mul (measurable_potential μ hK hF)
  have hQ : Measurable (fun q ↦ Q q * Q q) :=
    (measurable_potential μ hK hG).mul (measurable_potential μ hK hG)
  change (∫⁻ q, (P q + Q q)*(P q + Q q) ∂ν.prod μ) =
    (∫⁻ q, P q * P q ∂ν.prod μ) + (∫⁻ q, Q q * Q q ∂ν.prod μ) +
    2*(∫⁻ q, P q*Q q ∂ν.prod μ)
  simp_rw [show ∀ q, (P q + Q q)*(P q + Q q) =
      (P q * P q + Q q * Q q) + 2*(P q * Q q) by intro q; ring]
  have hPQ : Measurable (fun q ↦ P q * P q + Q q * Q q) := hP.add hQ
  rw [lintegral_add_left hPQ, lintegral_add_left hP,
    lintegral_const_mul' _ _ (by norm_num)]

/-- The mixed integral of the two absolute potentials is the original finite
spatial product covariance. -/
theorem potential_pair_eq_mixedEnergy {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, AdmissibleTests.absolutePotential μ K f z *
      AdmissibleTests.absolutePotential μ K g z ∂μ) = CovariancePairing.mixedEnergy μ K f g := by
  rw [← CovariancePairing.lintegral_absoluteTriple μ hK hf hg,
    lintegral_prod _ (CovariancePairing.measurable_absoluteTriple hK hf hg).aemeasurable,
    lintegral_lintegral_swap
      (f := fun (yz : X × X) (x : X) ↦ CovariancePairing.absoluteTriple K f g (yz,x))
      (CovariancePairing.measurable_absoluteTriple hK hf hg).aemeasurable]
  apply lintegral_congr
  intro z
  rw [AdmissibleTests.absolutePotential, AdmissibleTests.absolutePotential, ← lintegral_lintegral_mul]
  · exact (lintegral_prod _ (((hK.comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_norm.comp hf).ennreal_ofReal)).comp measurable_fst |>.mul
        (((hK.comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_norm.comp hg).ennreal_ofReal)).comp measurable_snd)).aemeasurable).symm
  · exact ((hK.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_norm.comp hf).ennreal_ofReal).aemeasurable
  · exact ((hK.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_norm.comp hg).ennreal_ofReal).aemeasurable

theorem signed_spatial_eq {f g : X → ℝ} (hf : AdmissibleTests.Admissible μ K f)
    (hg : AdmissibleTests.Admissible μ K g) (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    (∫ y, ∫ z, f y * g z * (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ) =
      (CovariancePairing.mixedEnergy μ K f g).toReal := by
  change (∫ y, ∫ z, CovariancePairing.covarianceIntegrand μ K f g (y,z) ∂μ ∂μ) = _
  rw [← integral_prod _ (CovariancePairing.integrable_covarianceIntegrand μ hK hf hg)]
  have hm := CovariancePairing.measurable_absoluteCovariance μ hK hf.1 hg.1
  have hfin := CovariancePairing.mixedEnergy_lt_top μ hK hf hg
  rw [← CovariancePairing.lintegral_absoluteCovariance μ hK hf.1 hg.1] at hfin ⊢
  rw [← integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [CovariancePairing.absoluteCovariance, CovariancePairing.covarianceIntegrand,
    ENNReal.toReal_mul, abs_of_nonneg (hfn _), abs_of_nonneg (hgn _),
    ENNReal.toReal_ofReal (hfn _), ENNReal.toReal_ofReal (hgn _)]

variable [SigmaFinite ν] [SigmaFinite μ]

/-- The actual signed Hilbert pairing equals the real readout of the original
mixed covariance, for the nonnegative tests used here. -/
theorem inner_fieldOfEnergy {F G : A × X → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hf : AdmissibleJointFields.energy ν μ (K := K) F < ⊤)
    (hg : AdmissibleJointFields.energy ν μ (K := K) G < ⊤)
    (hFn : ∀ q, 0 ≤ F q) (hGn : ∀ q, 0 ≤ G q) :
    inner ℝ (AdmissibleJointFields.fieldOfEnergy ν μ hK F hF hf)
      (AdmissibleJointFields.fieldOfEnergy ν μ hK G hG hg) =
        (mixed ν μ (K := K) F G).toReal := by
  have ha := JointCovarianceEnergy.admissible_ae μ hK ν hF hf
  have hb := JointCovarianceEnergy.admissible_ae μ hK ν hG hg
  unfold AdmissibleJointFields.fieldOfEnergy
  rw [AdmissibleJointFields.inner_fields ν μ hK _ _ ha hb]
  have hm : Measurable (fun q ↦ potential μ (K := K) F q * potential μ (K := K) G q) :=
    (measurable_potential μ hK hF).mul (measurable_potential μ hK hG)
  have hl := (lintegral_prod _ hm.aemeasurable :
    (∫⁻ q, potential μ (K := K) F q * potential μ (K := K) G q ∂ν.prod μ) = _)
  have hfin := mixed_lt_top ν μ hK hF hG hf hg
  rw [mixed, hl] at hfin ⊢
  rw [← integral_toReal hm.lintegral_prod_right'.aemeasurable
    (ae_lt_top hm.lintegral_prod_right' hfin.ne)]
  apply integral_congr_ae
  filter_upwards [ha,hb] with a ha hb
  rw [signed_spatial_eq μ hK ha hb (fun z ↦ hFn (a,z)) (fun z ↦ hGn (a,z))]
  congr 1
  exact (potential_pair_eq_mixedEnergy μ hK ha.1 hb.1).symm

end BCCK.PositiveMixedCovariance
