module
public import BCCK.RieszHeatConvolution
public import BCCK.RieszSobolev
public import BCCK.HeatL2Operator

/-! # Actual heat action on the full singular Riesz test class

Genuine positive Tonelli first proves finite weighted triples. Their signed
realizations are then integrable, giving actual Fubini and transform
intertwining, without restricting the original tests to L¹ or L². Positive
heat smoothing preserves the actual full finite absolute-energy class and
contracts its actual Riesz-transform seminorm. Infinite factor values retain
their weighted ENNReal convention until finiteness justifies real integration.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.RieszHeatAdmissible
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞}

/-- Finite actual absolute covariance energy gives an actual L² absolute potential. -/
theorem memLp_absolutePotential_toReal (hK : Measurable (Function.uncurry K))
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) :
    MemLp (fun x => (AdmissibleTests.absolutePotential μ K f x).toReal) 2 μ := by
  have habs : AdmissibleTests.Admissible μ K (fun y => |f y|) := by
    constructor
    · exact hf.1.norm
    · simpa only [AdmissibleTests.energy, abs_abs] using hf.2
  apply (AdmissiblePotential.memLp_potential μ hK habs).ae_eq
  filter_upwards [AdmissibleTests.absolutePotential_ae_lt_top μ hK hf] with x hx
  have he := AdmissiblePotential.integral_norm_row μ hK hf.1 hx
  simpa only [AdmissiblePotential.potential, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg, abs_abs] using he

/-- Genuine positive Tonelli associates measurable extended kernel actions. -/
theorem associate (H : X → X → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hH : Measurable (Function.uncurry H))
    (F : X → ℝ≥0∞) (hF : Measurable F) (x : X) :
    (∫⁻ z, K x z * (∫⁻ y, H z y * F y ∂μ) ∂μ) =
      ∫⁻ y, (∫⁻ z, K x z * H z y ∂μ) * F y ∂μ := by
  have hM : Measurable (fun q : X × X => K x q.1 * (H q.1 q.2 * F q.2)) :=
    (hK.comp (measurable_const.prodMk measurable_fst)).mul (hH.mul (hF.comp measurable_snd))
  calc
    _ = ∫⁻ z, ∫⁻ y, K x z * (H z y * F y) ∂μ ∂μ := by
      apply lintegral_congr
      intro z
      exact (lintegral_const_mul _ ((hH.comp (measurable_const.prodMk measurable_id)).mul hF)).symm
    _ = ∫⁻ y, ∫⁻ z, K x z * (H z y * F y) ∂μ ∂μ := lintegral_lintegral_swap hM.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      simp_rw [← mul_assoc]
      exact lintegral_mul_const _ ((hK.comp (measurable_const.prodMk measurable_id)).mul
        (hH.comp (measurable_id.prodMk measurable_const)))

/-- Actual kernel commutation passes through arbitrary measurable positive inputs by genuine Tonelli. -/
theorem positive_commute (H : X → X → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hH : Measurable (Function.uncurry H))
    (hc : ∀ x y, (∫⁻ z, K x z * H z y ∂μ) = ∫⁻ z, H x z * K z y ∂μ)
    (F : X → ℝ≥0∞) (hF : Measurable F) (x : X) :
    (∫⁻ z, K x z * (∫⁻ y, H z y * F y ∂μ) ∂μ) =
      ∫⁻ z, H x z * (∫⁻ y, K z y * F y ∂μ) ∂μ := by
  rw [associate μ H hK hH F hF x, associate μ K hH hK F hF x]
  simp_rw [hc]

/-- Actual positive heat smoothing retains the exact weighted-toReal potential value. -/
theorem heat_absolutePotential_eq_ofReal (H : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hH : Measurable (Function.uncurry H))
    (hn : ∀ x y, 0 ≤ H x y) (hmass : ∀ x, ∫ y, H x y ∂μ = 1)
    (B : ℝ) (hu : ∀ x y, H x y ≤ B)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) (x : X) :
    (∫⁻ y, ENNReal.ofReal (H x y) * AdmissibleTests.absolutePotential μ K f y ∂μ) =
      ENNReal.ofReal (∫ y, H x y * (AdmissibleTests.absolutePotential μ K f y).toReal ∂μ) := by
  have hi := HeatL2Operator.integrable_action_row μ H hH hn hmass B hu
    (memLp_absolutePotential_toReal μ hK hf) x
  have he : (∫⁻ y, ENNReal.ofReal (H x y) * AdmissibleTests.absolutePotential μ K f y ∂μ) =
      ∫⁻ y, ENNReal.ofReal (H x y * (AdmissibleTests.absolutePotential μ K f y).toReal) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [AdmissibleTests.absolutePotential_ae_lt_top μ hK hf] with y hy
    rw [ENNReal.ofReal_mul (hn x y), ENNReal.ofReal_toReal hy.ne]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all μ fun y => mul_nonneg (hn x y) ENNReal.toReal_nonneg)]

/-- Actual positive heat smoothing of the full absolute potential is finite at every point. -/
theorem heat_absolutePotential_lt_top (H : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hH : Measurable (Function.uncurry H))
    (hn : ∀ x y, 0 ≤ H x y) (hmass : ∀ x, ∫ y, H x y ∂μ = 1)
    (B : ℝ) (hu : ∀ x y, H x y ≤ B)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) (x : X) :
    (∫⁻ y, ENNReal.ofReal (H x y) * AdmissibleTests.absolutePotential μ K f y ∂μ) < ∞ := by
  rw [heat_absolutePotential_eq_ofReal μ H hK hH hn hmass B hu hf x]
  exact ENNReal.ofReal_lt_top

omit [SFinite μ] in
/-- Positivity of an actual factor converts finite weighted mass into genuine a.e. finiteness. -/
theorem ae_lt_top_of_positive_weight (F : X → ℝ≥0∞) (hF : Measurable F)
    (x : X) (hK : Measurable (Function.uncurry K)) (hpos : ∀ y, 0 < K x y)
    (hfinite : (∫⁻ y, K x y * F y ∂μ) < ∞) : ∀ᵐ y ∂μ, F y < ∞ := by
  filter_upwards [ae_lt_top ((hK.comp (measurable_const.prodMk measurable_id)).mul hF) hfinite.ne] with y hy
  exact ENNReal.lt_top_of_mul_ne_top_right hy.ne (hpos y).ne'

omit [SFinite μ] in
/-- Strictly positive genuine heat values give an actual strictly positive Riesz kernel. -/
theorem riesz_pos (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
    (γ : ℝ) (hγ : 0 < γ) (hpos : ∀ t > 0, ∀ x y, 0 < p t x y) (x y : X) :
    0 < RieszKernel.kernel γ p x y := by
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (γ - 1) * p s x y)) :=
    ((measurable_id.pow_const _).mul
      (hp.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).ennreal_ofReal
  have hI : 0 < ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (γ - 1) * p s x y) := by
    rw [lintegral_pos_iff_support hm, Measure.restrict_apply (measurableSet_support hm)]
    have hs : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (fun s : ℝ =>
        ENNReal.ofReal (s ^ (γ - 1) * p s x y)) ∩ Set.Ioi 0 := by
      intro s hs
      have hs₀ : 0 < s := zero_lt_one.trans hs.1
      exact ⟨(ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hs₀ _) (hpos s hs₀ x y))).ne', hs₀⟩
    exact (show 0 < volume (Set.Ioo (1 : ℝ) 2) by norm_num).trans_le (measure_mono hs)
  exact bot_lt_iff_ne_bot.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.Gamma_pos_of_pos hγ))).ne' hI.ne')

/-- Finite absolute covariance energy forces genuine heat-row convergence on the whole original class. -/
theorem integrable_heat_row_ae (H : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hH : Measurable (Function.uncurry H))
    (hn : ∀ x y, 0 ≤ H x y) (hmass : ∀ x, ∫ y, H x y ∂μ = 1)
    (B : ℝ) (hu : ∀ x y, H x y ≤ B)
    (hc : ∀ x y, (∫⁻ z, K x z * ENNReal.ofReal (H z y) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (H x z) * K z y ∂μ)
    (o : X) (hpos : ∀ y, 0 < K o y)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) :
    ∀ᵐ x ∂μ, Integrable (fun y => H x y * f y) μ := by
  let F := AdmissibleTests.absolutePotential μ (fun x y => ENNReal.ofReal (H x y)) f
  have hF : Measurable F := AdmissibleTests.measurable_absolutePotential μ (K := fun x y => ENNReal.ofReal (H x y)) hH.ennreal_ofReal hf.1
  have he := positive_commute μ (fun x y => ENNReal.ofReal (H x y)) hK hH.ennreal_ofReal hc
    (fun y => ENNReal.ofReal |f y|) hf.1.norm.ennreal_ofReal o
  have hfinite : (∫⁻ x, K o x * F x ∂μ) < ∞ :=
    he.trans_lt (heat_absolutePotential_lt_top μ H hK hH hn hmass B hu hf o)
  filter_upwards [ae_lt_top_of_positive_weight μ F hF o hK hpos hfinite] with x hx
  have hi := AdmissiblePotential.integrable_row μ (K := fun x y => ENNReal.ofReal (H x y)) hH.ennreal_ofReal hf.1 hx
  simpa only [ENNReal.toReal_ofReal (hn x _)] using hi

omit [SFinite μ] in
/-- A genuinely finite weighted extended integral gives the corresponding signed integral exactly. -/
theorem signed_weighted_integral (A : X → ℝ≥0∞) (hA : Measurable A) (c : ℝ)
    (hfinite : (∫⁻ z, A z * ENNReal.ofReal |c| ∂μ) < ∞) :
    (∫ z, (A z).toReal * c ∂μ) =
      (SignType.sign c : ℝ) * (∫⁻ z, A z * ENNReal.ofReal |c| ∂μ).toReal := by
  have he : ∀ z, (A z).toReal * c = (SignType.sign c : ℝ) *
      (A z * ENNReal.ofReal |c|).toReal := by
    intro z
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    calc
      _ = (A z).toReal * ((SignType.sign c : ℝ) * |c|) := by rw [sign_mul_abs]
      _ = _ := by ring
  simp_rw [he]
  rw [integral_const_mul, integral_toReal (hA.mul_const _).aemeasurable
    (ae_lt_top (hA.mul_const _) hfinite.ne)]

omit [SFinite μ] in
/-- Absolute weighted triple finiteness supplies genuine signed Fubini integrability. -/
theorem integrable_signed_product (A : X × X → ℝ≥0∞) (hA : Measurable A)
    (f : X → ℝ) (hf : Measurable f)
    (hfinite : (∫⁻ q, A q * ENNReal.ofReal |f q.2| ∂μ.prod μ) < ∞) :
    Integrable (fun q => (A q).toReal * f q.2) (μ.prod μ) := by
  have hi := integrable_toReal_of_lintegral_ne_top
    (hA.mul (hf.norm.ennreal_ofReal.comp measurable_snd)).aemeasurable hfinite.ne
  apply (integrable_norm_iff (hA.ennreal_toReal.mul (hf.comp measurable_snd)).aestronglyMeasurable).mp
  convert hi using 1
  ext q
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul, Real.norm_eq_abs ((A q).toReal), abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- Genuine extended triple integrals for both orders are finite on the full energy class. -/
theorem absolute_triples_lt_top (H : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hH : Measurable (Function.uncurry H))
    (hn : ∀ x y, 0 ≤ H x y) (hmass : ∀ x, ∫ y, H x y ∂μ = 1)
    (B : ℝ) (hu : ∀ x y, H x y ≤ B)
    (hc : ∀ x y, (∫⁻ z, K x z * ENNReal.ofReal (H z y) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (H x z) * K z y ∂μ)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) (x : X) :
    (∫⁻ q : X × X, (K x q.1 * ENNReal.ofReal (H q.1 q.2)) * ENNReal.ofReal |f q.2| ∂μ.prod μ) < ∞ ∧
    (∫⁻ q : X × X, (ENNReal.ofReal (H x q.1) * K q.1 q.2) * ENNReal.ofReal |f q.2| ∂μ.prod μ) < ∞ := by
  have hL : Measurable (fun q : X × X => (K x q.1 * ENNReal.ofReal (H q.1 q.2)) * ENNReal.ofReal |f q.2|) :=
    ((hK.comp (measurable_const.prodMk measurable_fst)).mul hH.ennreal_ofReal).mul
      (hf.1.norm.ennreal_ofReal.comp measurable_snd)
  have hR : Measurable (fun q : X × X => (ENNReal.ofReal (H x q.1) * K q.1 q.2) * ENNReal.ofReal |f q.2|) :=
    (((hH.comp (measurable_const.prodMk measurable_fst)).ennreal_ofReal).mul hK).mul
      (hf.1.norm.ennreal_ofReal.comp measurable_snd)
  have heL : (∫⁻ q : X × X, (K x q.1 * ENNReal.ofReal (H q.1 q.2)) * ENNReal.ofReal |f q.2| ∂μ.prod μ) =
      ∫⁻ z, K x z * (∫⁻ y, ENNReal.ofReal (H z y) * ENNReal.ofReal |f y| ∂μ) ∂μ := by
    rw [lintegral_prod _ hL.aemeasurable]
    apply lintegral_congr
    intro z
    simp_rw [mul_assoc]
    exact lintegral_const_mul _ (((hH.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul hf.1.norm.ennreal_ofReal)
  have heR : (∫⁻ q : X × X, (ENNReal.ofReal (H x q.1) * K q.1 q.2) * ENNReal.ofReal |f q.2| ∂μ.prod μ) =
      ∫⁻ z, ENNReal.ofReal (H x z) * AdmissibleTests.absolutePotential μ K f z ∂μ := by
    rw [lintegral_prod _ hR.aemeasurable]
    apply lintegral_congr
    intro z
    simp_rw [mul_assoc]
    exact lintegral_const_mul _ ((hK.comp (measurable_const.prodMk measurable_id)).mul hf.1.norm.ennreal_ofReal)
  rw [heL, heR]
  have hh := heat_absolutePotential_lt_top μ H hK hH hn hmass B hu hf x
  refine ⟨?_, hh⟩
  exact (positive_commute μ (fun x y => ENNReal.ofReal (H x y)) hK hH.ennreal_ofReal hc
    (fun y => ENNReal.ofReal |f y|) hf.1.norm.ennreal_ofReal x).trans_lt hh

/-- Actual finite weighted triples justify the signed heat/potential Fubini identity on the full class. -/
theorem signed_commute (H : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hH : Measurable (Function.uncurry H))
    (hn : ∀ x y, 0 ≤ H x y) (hmass : ∀ x, ∫ y, H x y ∂μ = 1)
    (B : ℝ) (hu : ∀ x y, H x y ≤ B)
    (hc : ∀ x y, (∫⁻ z, K x z * ENNReal.ofReal (H z y) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (H x z) * K z y ∂μ)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) (x : X) :
    (∫ z, (K x z).toReal * (∫ y, H z y * f y ∂μ) ∂μ) =
      ∫ z, H x z * (∫ y, (K z y).toReal * f y ∂μ) ∂μ := by
  let L : X × X → ℝ≥0∞ := fun q => K x q.1 * ENNReal.ofReal (H q.1 q.2)
  let R : X × X → ℝ≥0∞ := fun q => ENNReal.ofReal (H x q.1) * K q.1 q.2
  have hL : Measurable L := (hK.comp (measurable_const.prodMk measurable_fst)).mul hH.ennreal_ofReal
  have hR : Measurable R := ((hH.comp (measurable_const.prodMk measurable_fst)).ennreal_ofReal).mul hK
  obtain ⟨hLf, hRf⟩ := absolute_triples_lt_top μ H hK hH hn hmass B hu hc hf x
  have hiL := integrable_signed_product μ L hL f hf.1 hLf
  have hiR := integrable_signed_product μ R hR f hf.1 hRf
  have hmL : Measurable (fun q : X × X => L q * ENNReal.ofReal |f q.2|) :=
    hL.mul (hf.1.norm.ennreal_ofReal.comp measurable_snd)
  have hmR : Measurable (fun q : X × X => R q * ENNReal.ofReal |f q.2|) :=
    hR.mul (hf.1.norm.ennreal_ofReal.comp measurable_snd)
  have hLf' : (∫⁻ y, ∫⁻ z, L (z, y) * ENNReal.ofReal |f y| ∂μ ∂μ) < ∞ := by
    rw [← lintegral_lintegral_swap hmL.aemeasurable, ← lintegral_prod _ hmL.aemeasurable]
    exact hLf
  have hRf' : (∫⁻ y, ∫⁻ z, R (z, y) * ENNReal.ofReal |f y| ∂μ ∂μ) < ∞ := by
    rw [← lintegral_lintegral_swap hmR.aemeasurable, ← lintegral_prod _ hmR.aemeasurable]
    exact hRf
  have hinner : ∀ᵐ y ∂μ, (∫ z, (L (z, y)).toReal * f y ∂μ) =
      ∫ z, (R (z, y)).toReal * f y ∂μ := by
    have hmLs : Measurable (fun q : X × X => L (q.2, q.1) * ENNReal.ofReal |f q.1|) :=
      hmL.comp measurable_swap
    have hmRs : Measurable (fun q : X × X => R (q.2, q.1) * ENNReal.ofReal |f q.1|) :=
      hmR.comp measurable_swap
    filter_upwards [ae_lt_top hmLs.lintegral_prod_right hLf'.ne,
      ae_lt_top hmRs.lintegral_prod_right hRf'.ne] with y hyL hyR
    have hLy : Measurable (fun z => L (z, y)) := hL.comp (measurable_id.prodMk measurable_const)
    have hRy : Measurable (fun z => R (z, y)) := hR.comp (measurable_id.prodMk measurable_const)
    rw [signed_weighted_integral μ (fun z => L (z, y)) hLy _ hyL,
      signed_weighted_integral μ (fun z => R (z, y)) hRy _ hyR,
      lintegral_mul_const _ hLy, lintegral_mul_const _ hRy]
    rw [show (∫⁻ z, L (z, y) ∂μ) = ∫⁻ z, R (z, y) ∂μ from hc x y]
  calc
    _ = ∫ z, ∫ y, (L (z, y)).toReal * f y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      simp only [L, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn z y), mul_assoc]
    _ = ∫ y, ∫ z, (L (z, y)).toReal * f y ∂μ ∂μ := integral_integral_swap hiL
    _ = ∫ y, ∫ z, (R (z, y)).toReal * f y ∂μ ∂μ := integral_congr_ae hinner
    _ = ∫ z, ∫ y, (R (z, y)).toReal * f y ∂μ ∂μ := (integral_integral_swap hiR).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      simp only [R, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn x z), mul_assoc]

/-- The full measurable finite absolute-energy class is preserved by the genuine heat integral. -/
theorem admissible_heat (H : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hH : Measurable (Function.uncurry H))
    (hn : ∀ x y, 0 ≤ H x y) (hmass : ∀ x, ∫ y, H x y ∂μ = 1)
    (hsym : ∀ x y, H x y = H y x) (B : ℝ) (hu : ∀ x y, H x y ≤ B)
    (hc : ∀ x y, (∫⁻ z, K x z * ENNReal.ofReal (H z y) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (H x z) * K z y ∂μ)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) :
    AdmissibleTests.Admissible μ K (fun x => ∫ y, H x y * f y ∂μ) := by
  let g : X → ℝ := fun x => ∫ y, H x y * f y ∂μ
  let F := AdmissibleTests.absolutePotential μ K f
  let G : X → ℝ := fun x => ∫ y, H x y * (F y).toReal ∂μ
  have hgm : Measurable g :=
    (hH.mul (hf.1.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hFm := memLp_absolutePotential_toReal μ hK hf
  have hGm : MemLp G 2 μ := by
    have hh := HeatL2Operator.memLp_action μ H hH hn hmass B hu hsym (hFm.toLp (fun y => (F y).toReal))
    apply hh.ae_eq
    apply ae_of_all
    intro x
    apply integral_congr_ae
    filter_upwards [hFm.coeFn_toLp] with y hy
    rw [hy]
  have hGn : ∀ x, 0 ≤ G x := fun x => integral_nonneg fun y => mul_nonneg (hn x y) ENNReal.toReal_nonneg
  have hrow : ∀ z, ENNReal.ofReal |g z| ≤
      AdmissibleTests.absolutePotential μ (fun x y => ENNReal.ofReal (H x y)) f z := by
    intro z
    have hh := AdmissiblePotential.enorm_potential_le μ (K := fun x y => ENNReal.ofReal (H x y)) (f := f) z
    simpa only [AdmissiblePotential.potential, ENNReal.toReal_ofReal (hn z _),
      Real.enorm_eq_ofReal_abs] using hh
  have hbound : ∀ x, AdmissibleTests.absolutePotential μ K g x ≤ ENNReal.ofReal (G x) := by
    intro x
    calc
      _ ≤ ∫⁻ z, K x z * AdmissibleTests.absolutePotential μ (fun a b => ENNReal.ofReal (H a b)) f z ∂μ :=
        lintegral_mono fun z => mul_le_mul' le_rfl (hrow z)
      _ = ∫⁻ z, ENNReal.ofReal (H x z) * F z ∂μ :=
        positive_commute μ (fun a b => ENNReal.ofReal (H a b)) hK hH.ennreal_ofReal hc
          (fun y => ENNReal.ofReal |f y|) hf.1.norm.ennreal_ofReal x
      _ = ENNReal.ofReal (G x) := heat_absolutePotential_eq_ofReal μ H hK hH hn hmass B hu hf x
  refine ⟨hgm, ?_⟩
  rw [AdmissibleTests.energy_eq_square μ hK hgm]
  have hle : (∫⁻ x, AdmissibleTests.absolutePotential μ K g x ^ 2 ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ := by
    apply lintegral_mono
    intro x
    calc
      _ ≤ (ENNReal.ofReal (G x)) ^ 2 := pow_le_pow_left' (hbound x) 2
      _ = _ := (ENNReal.ofReal_pow (hGn x) 2).symm
  apply hle.trans_lt
  rw [← ofReal_integral_eq_lintegral_ofReal hGm.integrable_sq (ae_of_all μ fun x => sq_nonneg (G x))]
  exact ENNReal.ofReal_lt_top

section ActualHeat
variable (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z => p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
include hp hn hmass hsym hCK hu

/-- The actual heat/Riesz signed integral identity holds on the whole original finite-energy class. -/
theorem riesz_signed_commute (γ t : ℝ) (ht : 0 < t)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) f) (x : X) :
    (∫ z, (RieszKernel.kernel γ p x z).toReal * (∫ y, p t z y * f y ∂μ) ∂μ) =
      ∫ z, p t x z * (∫ y, (RieszKernel.kernel γ p z y).toReal * f y ∂μ) ∂μ :=
  signed_commute μ (p t) (RieszKernel.measurable γ p hp)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn t ht) (hmass t ht)
    (C * t ^ (-r)) (hu t ht)
    (fun x y => (RieszHeatConvolution.commute μ p hp hn hCK hsym γ t ht x y).symm) hf x

/-- Genuine heat row integrability for every original admissible Riesz test, with no L¹ restriction. -/
theorem riesz_integrable_heat_row_ae (γ : ℝ) (hγ : 0 < γ)
    (hpos : ∀ t > 0, ∀ x y, 0 < p t x y) (o : X) (t : ℝ) (ht : 0 < t)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) f) :
    ∀ᵐ x ∂μ, Integrable (fun y => p t x y * f y) μ :=
  integrable_heat_row_ae μ (p t) (RieszKernel.measurable γ p hp)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn t ht) (hmass t ht)
    (C * t ^ (-r)) (hu t ht)
    (fun x y => (RieszHeatConvolution.commute μ p hp hn hCK hsym γ t ht x y).symm)
    o (riesz_pos p hp γ hγ hpos o) hf

/-- The original full Riesz covariance-energy class is preserved by actual positive-time heat. -/
theorem riesz_admissible_heat (γ t : ℝ) (ht : 0 < t)
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) f) :
    AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) (fun x => ∫ y, p t x y * f y ∂μ) :=
  admissible_heat μ (p t) (RieszKernel.measurable γ p hp)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn t ht) (hmass t ht) (hsym t)
    (C * t ^ (-r)) (hu t ht)
    (fun x y => (RieszHeatConvolution.commute μ p hp hn hCK hsym γ t ht x y).symm) hf

/-- Actual integral heat action lands in the full original Riesz test class. -/
def heatTest (γ t : ℝ) (ht : 0 < t) (f : RieszSobolev.TestSpace μ γ p hp) :
    RieszSobolev.TestSpace μ γ p hp :=
  ⟨fun x => ∫ y, p t x y * (f : X → ℝ) y ∂μ, riesz_admissible_heat μ p hp hn hmass hsym hCK r C hu γ t ht f.property⟩

/-- Genuine signed full-class Fubini identifies the actual Riesz transform of the actual heat test. -/
theorem transform_heatTest (γ t : ℝ) (ht : 0 < t) (f : RieszSobolev.TestSpace μ γ p hp) :
    RieszSobolev.transform μ γ p hp (heatTest μ p hp hn hmass hsym hCK r C hu γ t ht f) =
      HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht (RieszSobolev.transform μ γ p hp f) := by
  apply Lp.ext
  filter_upwards [RieszSobolev.transform_ae_eq μ γ p hp (heatTest μ p hp hn hmass hsym hCK r C hu γ t ht f),
    HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu t ht (RieszSobolev.transform μ γ p hp f)] with x hx htx
  rw [hx, htx]
  change (∫ z, (RieszKernel.kernel γ p x z).toReal * (∫ y, p t z y * (f : X → ℝ) y ∂μ) ∂μ) = _
  rw [riesz_signed_commute μ p hp hn hmass hsym hCK r C hu γ t ht f.property x]
  apply integral_congr_ae
  filter_upwards [RieszSobolev.transform_ae_eq μ γ p hp f] with z hz
  rw [hz]

/-- The actual Sobolev seminorm contracts on the whole original Riesz test class. -/
theorem norm_transform_heatTest_le (γ t : ℝ) (ht : 0 < t) (f : RieszSobolev.TestSpace μ γ p hp) :
    ‖RieszSobolev.transform μ γ p hp (heatTest μ p hp hn hmass hsym hCK r C hu γ t ht f)‖ ≤
      ‖RieszSobolev.transform μ γ p hp f‖ := by
  rw [transform_heatTest μ p hp hn hmass hsym hCK r C hu γ t ht f]
  calc
    _ ≤ ‖HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht‖ * ‖RieszSobolev.transform μ γ p hp f‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖RieszSobolev.transform μ γ p hp f‖ := mul_le_mul_of_nonneg_right
      (HeatL2Operator.norm_atTime_le μ p hp hn hmass hsym r C hu t ht) (norm_nonneg _)
    _ = _ := one_mul _

end ActualHeat
end BCCK.RieszHeatAdmissible
