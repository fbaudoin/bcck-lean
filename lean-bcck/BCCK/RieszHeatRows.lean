module
public import BCCK.RieszBoundedTests
public import BCCK.RieszHeatAdmissible
public import BCCK.HeatCovarianceIntegral

/-! # Genuine positive-time heat rows in the full Riesz Sobolev space

Rows are actual original heat functions, shown admissible from their genuine
L¹ and L∞ properties. Positive heat/Riesz Tonelli and CK give their literal
smoothed covariance. No point delta or spectral negative-power identity is used.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.RieszHeatRows
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z => p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
include hp hn hu
omit [SFinite μ] in
/-- Actual row measurability and the fixed-positive-time heat bound give genuine essential boundedness. -/
theorem memLp_top_row (t : ℝ) (ht : 0 < t) (x : X) : MemLp (p t x) ∞ μ := by
  have hm : Measurable (p t x) := hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  apply memLp_top_of_bound hm.aestronglyMeasurable (C * t ^ (-r))
  exact ae_of_all μ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht x y)]
    exact hu t ht x y

include hmass hsym hCK
/-- Genuine row mass1 and the uniform heat bound put the original heat row in the full test class. -/
theorem mem_testSpace_row (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (t : ℝ) (ht : 0 < t) (x : X) : p t x ∈ RieszSobolev.TestSpace μ γ p hp :=
  RieszBoundedTests.mem_testSpace μ p hp hn hmass r C hu γ hγ h2γr hsym hCK
    (hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (HeatL2Operator.integrable_kernel_row μ (p t) (hmass t ht) x)
    (memLp_top_row μ p hp hn r C hu t ht x)

/-- The actual heat function as an original full admissible test, with no point-vector surrogate. -/
def testRow (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (t : ℝ) (ht : 0 < t) (x : X) : RieszSobolev.TestSpace μ γ p hp :=
  ⟨p t x, mem_testSpace_row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x⟩

/-- The actual heat row in the same covariance-null Sobolev completion. -/
def row (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (t : ℝ) (ht : 0 < t) (x : X) : RieszSobolev.Sobolev μ γ p hp :=
  RieszSobolev.embed μ γ p hp (testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x)

omit hmass hu in
/-- Genuine heat symmetry identifies the absolute Riesz potential of an original positive heat row. -/
theorem absolutePotential_row (γ t : ℝ) (ht : 0 < t) (x z : X) :
    AdmissibleTests.absolutePotential μ (RieszKernel.kernel γ p) (p t x) z =
      RieszHeatConvolution.shifted γ p t z x := by
  rw [AdmissibleTests.absolutePotential, ← RieszHeatConvolution.right_convolution μ p hp hn hCK hsym γ t ht z x]
  apply lintegral_congr
  intro y
  rw [abs_of_nonneg (hn t ht x y), hsym t x y]

/-- The actual Riesz transform of a heat row is the literal shifted Riesz integral a.e. -/
theorem transform_testRow_ae (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (t : ℝ) (ht : 0 < t) (x : X) (hC : 0 ≤ C) :
    (RieszSobolev.transform μ γ p hp (testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x) : X → ℝ) =ᵐ[μ]
      (fun z => (RieszHeatConvolution.shifted γ p t z x).toReal) := by
  filter_upwards [RieszSobolev.transform_ae_eq μ γ p hp
    (testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x)] with z hz
  rw [hz]
  have hγr : γ < r := by linarith
  have hfin : AdmissibleTests.absolutePotential μ (RieszKernel.kernel γ p) (p t x) z < ∞ := by
    rw [absolutePotential_row μ p hp hn hsym hCK γ t ht x z]
    exact RieszHeatConvolution.shifted_lt_top p hp hn γ r C hγ hγr hC hu t ht z x
  have he := AdmissiblePotential.integral_norm_row μ (RieszKernel.measurable γ p hp) (f := p t x)
    (hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hfin
  rw [absolutePotential_row μ p hp hn hsym hCK γ t ht x z] at he
  simpa only [testRow, norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (hn t ht x _)] using he

omit hmass hu in
/-- Positive heat/Riesz Tonelli and actual CK give the literal extended covariance of two heat rows. -/
theorem extended_covariance (δ t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : X) :
    (∫⁻ z, ∫⁻ w, ENNReal.ofReal (p t x z) * ENNReal.ofReal (p s y w) *
      RieszKernel.kernel δ p z w ∂μ ∂μ) =
      RieszHeatConvolution.shifted δ p (t + s) x y := by
  have hrow : Measurable (fun w => ENNReal.ofReal (p s w y)) :=
    (hp.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).ennreal_ofReal
  have he := RieszHeatAdmissible.positive_commute μ (fun a b => ENNReal.ofReal (p t a b))
    (RieszKernel.measurable δ p hp)
    (hp.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    (fun a b => (RieszHeatConvolution.commute μ p hp hn hCK hsym δ t ht a b).symm)
    (fun w => ENNReal.ofReal (p s w y)) hrow x
  calc
    _ = ∫⁻ z, ENNReal.ofReal (p t x z) *
        (∫⁻ w, RieszKernel.kernel δ p z w * ENNReal.ofReal (p s w y) ∂μ) ∂μ := by
      apply lintegral_congr
      intro z
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro w
      rw [hsym s y w]
      ring
    _ = ∫⁻ z, RieszKernel.kernel δ p x z *
        (∫⁻ w, ENNReal.ofReal (p t z w) * ENNReal.ofReal (p s w y) ∂μ) ∂μ := he.symm
    _ = ∫⁻ z, RieszKernel.kernel δ p x z * ENNReal.ofReal (p (t + s) z y) ∂μ := by
      apply lintegral_congr
      intro z
      congr 1
      rw [← (hCK t ht s hs z y).2, ofReal_integral_eq_lintegral_ofReal (hCK t ht s hs z y).1
        (ae_of_all μ fun w => mul_nonneg (hn t ht z w) (hn s hs w y))]
      apply lintegral_congr
      intro w
      exact (ENNReal.ofReal_mul (hn t ht z w)).symm
    _ = _ := RieszHeatConvolution.right_convolution μ p hp hn hCK hsym δ (t + s) (add_pos ht hs) x y

omit hmass hsym hCK in
/-- Positive-time smoothing has the exact literal Gamma-normalized real integral. -/
theorem shifted_toReal (δ : ℝ) (hδ : 0 < δ) (hδr : δ < r) (hC : 0 ≤ C)
    (t : ℝ) (ht : 0 < t) (x y : X) :
    (RieszHeatConvolution.shifted δ p t x y).toReal =
      (Real.Gamma δ)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (δ - 1) * p (t + u) x y := by
  have hi := (RieszHeatConvolution.shifted_bound p hp hn δ r C hδ hδr hC hu t ht x y).1
  have hnonneg : 0 ≤ (Real.Gamma δ)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (δ - 1) * p (t + u) x y := by
    apply mul_nonneg (inv_pos.mpr (Real.Gamma_pos_of_pos hδ)).le
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu'
    exact mul_nonneg (Real.rpow_nonneg hu'.le _) (hn (t + u) (add_pos ht hu') x y)
  rw [RieszHeatConvolution.shifted, RieszKernel.eq_of_integrable δ hδ _ x y hi
    (fun u hu' => hn (t + u) (add_pos ht hu') x y), ENNReal.toReal_ofReal hnonneg]

omit hmass in
/-- The genuine signed real heat-row covariance equals the finite shifted extended Riesz value. -/
theorem real_covariance (δ : ℝ) (hδ : 0 < δ) (hδr : δ < r) (hC : 0 ≤ C)
    (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : X) :
    (∫ z, ∫ w, p t x z * p s y w * (RieszKernel.kernel δ p z w).toReal ∂μ ∂μ) =
      (RieszHeatConvolution.shifted δ p (t + s) x y).toReal := by
  let W : X × X → ℝ≥0∞ := fun q => ENNReal.ofReal (p t x q.1) *
    ENNReal.ofReal (p s y q.2) * RieszKernel.kernel δ p q.1 q.2
  have hW : Measurable W :=
    (((hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).ennreal_ofReal).mul
      ((hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal)).mul
      (RieszKernel.measurable δ p hp)
  have he : (∫⁻ q, W q ∂μ.prod μ) = RieszHeatConvolution.shifted δ p (t + s) x y := by
    rw [lintegral_prod _ hW.aemeasurable]
    exact extended_covariance μ p hp hn hsym hCK δ t s ht hs x y
  have hfin : (∫⁻ q, W q ∂μ.prod μ) < ∞ := he.trans_lt
    (RieszHeatConvolution.shifted_lt_top p hp hn δ r C hδ hδr hC hu (t + s) (add_pos ht hs) x y)
  have hi := integrable_toReal_of_lintegral_ne_top hW.aemeasurable hfin.ne
  have hreal : ∀ q, (W q).toReal = p t x q.1 * p s y q.2 * (RieszKernel.kernel δ p q.1 q.2).toReal := by
    intro q
    simp only [W, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn t ht x q.1),
      ENNReal.toReal_ofReal (hn s hs y q.2)]
  calc
    _ = ∫ z, ∫ w, (W (z, w)).toReal ∂μ ∂μ := by simp_rw [hreal]
    _ = ∫ q, (W q).toReal ∂μ.prod μ := (integral_prod _ hi).symm
    _ = (∫⁻ q, W q ∂μ.prod μ).toReal := integral_toReal hW.aemeasurable (ae_lt_top hW hfin.ne)
    _ = _ := congrArg ENNReal.toReal he

/-- The actual completed Sobolev covariance of two heat rows has the literal normalized shifted-time formula. -/
theorem inner_rows (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : X) :
    inner ℝ (row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x)
      (row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr s hs y) =
      (Real.Gamma (2 * γ))⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ (2 * γ - 1) * p ((t + s) + u) x y := by
  rw [row, row, RieszSobolev.embed, SobolevCompletion.inner_embed,
    RieszSobolev.inner_transform μ γ p hp hγ hn hsym hCK]
  change (∫ z, ∫ w, p t x z * p s y w * (RieszKernel.kernel (2 * γ) p z w).toReal ∂μ ∂μ) = _
  rw [real_covariance μ p hp hn hsym hCK r C hu (2 * γ) (mul_pos two_pos hγ) h2γr hC t s ht hs x y,
    shifted_toReal p hp hn r C hu (2 * γ) (mul_pos two_pos hγ) h2γr hC (t + s) (add_pos ht hs) x y]

/-- The actual completed realization of the original heat row is its literal normalized shifted integral. -/
theorem realization_row_ae (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (t : ℝ) (ht : 0 < t) (x : X) :
    (RieszSobolev.realization μ γ p hp (row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x) : X → ℝ) =ᵐ[μ]
      (fun z => (Real.Gamma γ)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (γ - 1) * p (t + u) x z) := by
  rw [row, RieszSobolev.realization_embed]
  filter_upwards [transform_testRow_ae μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x hC] with z hz
  rw [hz, shifted_toReal p hp hn r C hu γ hγ (by linarith) hC t ht z x]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [hsym (t + u) z x]

/-- The genuine heat-row Sobolev squared norm has its exact normalized diagonal time integral. -/
theorem norm_row_sq_eq (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (t : ℝ) (ht : 0 < t) (x : X) :
    ‖row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x‖ ^ 2 =
      (Real.Gamma (2 * γ))⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ (2 * γ - 1) * p (2 * t + u) x x := by
  rw [← real_inner_self_eq_norm_sq, inner_rows μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC t t ht ht x x]
  congr 2
  funext u
  rw [two_mul t]

/-- The exact Gamma ratio and doubled time in the source heat-row Sobolev estimate. -/
theorem norm_row_sq_le (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (t : ℝ) (ht : 0 < t) (x : X) :
    ‖row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x‖ ^ 2 ≤
      (C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * (2 * t) ^ (2 * γ - r) := by
  rw [norm_row_sq_eq μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC t ht x]
  have hi := (RieszHeatConvolution.shifted_bound p hp hn (2 * γ) r C
    (mul_pos two_pos hγ) h2γr hC hu (2 * t) (mul_pos two_pos ht) x x).1
  have hb := HeatCovarianceIntegral.integrable γ r t hγ h2γr ht
  have he : (∫ u in Ioi (0 : ℝ), u ^ (2 * γ - 1) * p (2 * t + u) x x) ≤
      ∫ u in Ioi (0 : ℝ), C * (u ^ (2 * γ - 1) * (u + 2 * t) ^ (-r)) := by
    apply integral_mono_ae hi (hb.const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu'
    have hh := mul_le_mul_of_nonneg_left
      (hu (2 * t + u) (add_pos (mul_pos two_pos ht) hu') x x)
      (Real.rpow_nonneg hu'.le (2 * γ - 1))
    rw [show (2 * t + u) ^ (-r) = (u + 2 * t) ^ (-r) by rw [add_comm]] at hh
    convert hh using 1; ring
  calc
    _ ≤ (Real.Gamma (2 * γ))⁻¹ *
        ∫ u in Ioi (0 : ℝ), C * (u ^ (2 * γ - 1) * (u + 2 * t) ^ (-r)) :=
      mul_le_mul_of_nonneg_left he (inv_pos.mpr (Real.Gamma_pos_of_pos (mul_pos two_pos hγ))).le
    _ = C * ((Real.Gamma (2 * γ))⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (2 * γ - 1) * (u + 2 * t) ^ (-r)) := by
      rw [integral_const_mul]
      ring
    _ = _ := by rw [HeatCovarianceIntegral.normalized γ r t hγ h2γr ht]; ring

/-- The same exact constant bounds the genuine two-point heat-row covariance uniformly in both endpoints. -/
theorem inner_rows_le (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (t : ℝ) (ht : 0 < t) (x y : X) :
    inner ℝ (row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x)
      (row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht y) ≤
        (C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * (2 * t) ^ (2 * γ - r) := by
  have hx := norm_row_sq_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC t ht x
  have hy := norm_row_sq_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC t ht y
  have hh := sq_nonneg ‖row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x -
    row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht y‖
  rw [norm_sub_sq_real] at hh
  linarith

/-- Exact fixed heat-row norm coefficient, before the time and endpoints are chosen. -/
def normConstant (γ r C : ℝ) : ℝ :=
  Real.sqrt ((C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r))

/-- Taking the genuine norm square root gives the source t^(γ−r/2) scaling. -/
theorem norm_row_le (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (t : ℝ) (ht : 0 < t) (x : X) :
    ‖row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x‖ ≤
      normConstant γ r C * t ^ (γ - r / 2) := by
  have hK : 0 ≤ (C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r) :=
    mul_nonneg (div_nonneg (mul_nonneg hC (Real.Gamma_pos_of_pos (sub_pos.mpr h2γr)).le)
      (Real.Gamma_pos_of_pos ((mul_pos two_pos hγ).trans h2γr)).le)
      (Real.rpow_pos_of_pos two_pos _).le
  have hpow : (t ^ (γ - r / 2)) ^ 2 = t ^ (2 * γ - r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.le _))).mp
  rw [mul_pow, Real.sq_sqrt hK, hpow]
  have hh := norm_row_sq_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC t ht x
  rw [Real.mul_rpow (by norm_num) ht.le] at hh
  simpa only [mul_assoc] using hh

/-- The source uniform-in-space norm bound has a strictly positive constant fixed before time. -/
theorem norm_scaling (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ x : X,
      ‖row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x‖ ≤ D * t ^ (γ - r / 2) := by
  refine ⟨normConstant γ r C, ?_, fun t ht x => norm_row_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC.le t ht x⟩
  apply Real.sqrt_pos.mpr
  exact mul_pos (div_pos (mul_pos hC (Real.Gamma_pos_of_pos (sub_pos.mpr h2γr)))
    (Real.Gamma_pos_of_pos ((mul_pos two_pos hγ).trans h2γr))) (Real.rpow_pos_of_pos two_pos _)

end BCCK.RieszHeatRows
