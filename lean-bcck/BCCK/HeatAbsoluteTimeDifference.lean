module

public import BCCK.PositivePotentialDomination
public import BCCK.RieszHeatRows
public import BCCK.HeatWeightedTimeIncrement
public import BCCK.SourceRieszSpectralAgreement
public import BCCK.InverseHeatRows

/-! # Actual absolute heat differences as original finite-energy Sobolev tests -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.HeatAbsoluteTimeDifference

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

/-- The original literal absolute difference, before passing to any quotient. -/
def value (s t : ℝ) (x z : X) : ℝ := |p t x z - p s x z|

include hp in
omit [SFinite μ] in
/-- Joint original kernel measurability gives measurability of the literal absolute difference. -/
theorem measurable_value (s t : ℝ) (x : X) : Measurable (value p s t x) :=
  by
    change Measurable (fun z ↦ |p t x z - p s x z|)
    simpa only [Real.norm_eq_abs, Function.comp_apply, Pi.sub_apply, id_eq] using
      ((hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
        (hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).norm

include hn in
omit [MeasurableSpace X] [SFinite μ] in
/-- The absolute difference is dominated by the sum of the two original positive rows. -/
theorem value_le (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x z : X) :
    value p s t x z ≤ p t x z + p s x z :=
  abs_sub_le_iff.mpr ⟨by linarith [hn t ht x z, hn s hs x z],
    by linarith [hn t ht x z, hn s hs x z]⟩

include hmass in
omit [SFinite μ] in
/-- The literal absolute difference is genuinely integrable in the original space. -/
theorem integrable_value (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X) :
    Integrable (value p s t x) μ := by
  change Integrable (fun z ↦ |p t x z - p s x z|) μ
  simpa only [ Real.norm_eq_abs, Pi.sub_apply] using
    ((HeatL2Operator.integrable_kernel_row μ (p t) (hmass t ht) x).sub
      (HeatL2Operator.integrable_kernel_row μ (p s) (hmass s hs) x)).norm

include hp hn hu in
omit [SFinite μ] in
/-- The literal absolute difference is genuinely essentially bounded. -/
theorem memLp_top_value (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X) :
    MemLp (value p s t x) ∞ μ := by
  change MemLp (fun z ↦ |p t x z - p s x z|) ∞ μ
  simpa only [ Real.norm_eq_abs, Pi.sub_apply] using
    ((RieszHeatRows.memLp_top_row μ p hp hn r C hu t ht x).sub
      (RieszHeatRows.memLp_top_row μ p hp hn r C hu s hs x)).norm

include hp hn hmass hsym hCK hu in
/-- Every positive-time absolute difference lies in the actual full Riesz test class. -/
theorem mem_testSpace (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X) :
    value p s t x ∈ RieszSobolev.TestSpace μ γ p hp := by
  let a := RieszHeatRows.testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x
  let b := RieszHeatRows.testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr s hs x
  apply AdmissibleTests.admissible_of_abs_le μ (measurable_value p hp s t x) (a + b).property
  intro z
  change |(|p t x z - p s x z|)| ≤ |p t x z + p s x z|
  rw [abs_abs, abs_of_nonneg (add_nonneg (hn t ht x z) (hn s hs x z))]
  exact value_le p hn s t hs ht x z

/-- The same literal absolute difference, now as its genuine original admissible test. -/
def test (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X) : RieszSobolev.TestSpace μ γ p hp :=
  ⟨value p s t x, mem_testSpace μ p hp hn hmass hsym hCK r C hu γ hγ h2γr s t hs ht x⟩

/-- Its image in the original covariance-null Sobolev completion. -/
def element (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X) : RieszSobolev.Sobolev μ γ p hp :=
  RieszSobolev.embed μ γ p hp (test μ p hp hn hmass hsym hCK r C hu γ hγ h2γr s t hs ht x)

include hp hn hmass hsym hCK hu in
/-- A positive two-row majorant bounds the absolute-difference norm without cancellation. -/
theorem norm_element_le_majorant (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X)
    (a b D : ℝ) (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D)
    (hbound : ∀ z, value p s t x z ≤ D * (p a x z + p b x z)) :
    ‖element μ p hp hn hmass hsym hCK r C hu γ hγ h2γr s t hs ht x‖ ≤
      D * (‖RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr a ha x‖ +
        ‖RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr b hb x‖) := by
  let fa := RieszHeatRows.testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr a ha x
  let fb := RieszHeatRows.testRow μ p hp hn hmass hsym hCK r C hu γ hγ h2γr b hb x
  have hdom := RieszPositiveDomination.norm_embed_le μ γ p hp
    (test μ p hp hn hmass hsym hCK r C hu γ hγ h2γr s t hs ht x) (D • (fa + fb))
    (fun z ↦ abs_nonneg _) hbound
  apply hdom.trans
  rw [map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hD


/-- Numeric prefactor for a positive-order, all-time absolute difference. -/
def normCoefficient (γ r C K d : ℝ) : ℝ :=
  2 * (RieszHeatRows.normConstant γ r C + 1) * (K * d ^ (γ-r/2) + 1)

theorem normCoefficient_pos (γ r C K d : ℝ) (hK : 0 < K) (hd : 0 < d) :
    0 < normCoefficient γ r C K d := by
  have hd' := Real.rpow_pos_of_pos hd (γ-r/2)
  unfold normCoefficient RieszHeatRows.normConstant
  positivity

/-- Numeric heat-row bound at order zero. -/
def whiteRowCoefficient (r C : ℝ) : ℝ :=
  HeatInverseSmoothing.heatConstant r C / (2:ℝ)^(-r/2)

theorem whiteRowCoefficient_pos (r C : ℝ) : 0 < whiteRowCoefficient r C :=
  div_pos (HeatInverseSmoothing.heatConstant_pos r C) (Real.rpow_pos_of_pos two_pos _)

/-- Numeric prefactor for the physical white all-time absolute difference. -/
def whiteNormCoefficient (r C K d : ℝ) : ℝ :=
  2 * whiteRowCoefficient r C * (K*d^(-r/2)+1)

theorem whiteNormCoefficient_pos (r C K d : ℝ) (hK : 0 < K) (hd : 0 < d) :
    0 < whiteNormCoefficient r C K d := by
  have hN := whiteRowCoefficient_pos r C
  have hd' := Real.rpow_pos_of_pos hd (-r/2)
  unfold whiteNormCoefficient
  positivity

include hp hn hmass hsym hCK hu in
/-- Positive-order absolute time differences satisfy the all-time source norm scaling. -/
theorem norm_scaling_fixed (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (θ : ℝ) (hθ : 0 < θ) (K d : ℝ) (hK : 0 < K) (hd : 1 ≤ d)
    (hweighted : ∀ s t, 0 < s → s ≤ t → t ≤ 2 * s → ∀ x z,
      value p s t x z ≤ K * ((t - s) / s) ^ θ * (p (d * t) x z + p (d * s) x z))
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (x : X) :
      ‖element μ p hp hn hmass hsym hCK r C hu γ hγ h2γr s t hs (hs.trans_le hst) x‖ ≤
        normCoefficient γ r C K d * ((t - s) / s) ^ θ * s ^ (γ - r / 2) := by
  let N := RieszHeatRows.normConstant γ r C + 1
  let e := γ - r / 2
  have hN : 0 < N := by dsimp [N, RieszHeatRows.normConstant]; positivity
  have he : e < 0 := by dsimp [e]; linarith
  have hd0 : 0 < d := by linarith
  have hde : 0 < d ^ e := Real.rpow_pos_of_pos hd0 _
  have hrow : ∀ a, ∀ ha : 0 < a, ∀ x,
      ‖RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr a ha x‖ ≤ N * a ^ e := by
    intro a ha x
    apply (RieszHeatRows.norm_row_le μ p hp hn hmass hsym hCK r C hu
      γ hγ h2γr hC a ha x).trans
    exact mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (Real.rpow_nonneg ha.le _)
  let M := 2 * N * (K * d ^ e + 1)
  have hM : 0 < M := mul_pos (mul_pos two_pos hN) (by positivity)
  change _ ≤ M * _ * _
  have ht : 0 < t := hs.trans_le hst
  have hδ : 0 ≤ (t - s) / s := div_nonneg (sub_nonneg.mpr hst) hs.le
  have hδθ : 0 ≤ ((t - s) / s) ^ θ := Real.rpow_nonneg hδ _
  have hse : 0 ≤ s ^ e := Real.rpow_nonneg hs.le _
  by_cases hnear : t ≤ 2 * s
  · have hdt := mul_pos hd0 ht
    have hds := mul_pos hd0 hs
    have hrt := (hrow (d * t) hdt x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hds (mul_le_mul_of_nonneg_left hst hd0.le) he.le) hN.le)
    have hrs := hrow (d * s) hds x
    have hmajor := norm_element_le_majorant μ p hp hn hmass hsym hCK r C hu γ hγ h2γr
      s t hs ht x (d * t) (d * s) (K * ((t - s) / s) ^ θ) hdt hds
      (mul_nonneg hK.le hδθ) (hweighted s t hs hst hnear x)
    calc
      _ ≤ K * ((t - s) / s) ^ θ * (N * (d * s) ^ e + N * (d * s) ^ e) :=
        hmajor.trans (mul_le_mul_of_nonneg_left (add_le_add hrt hrs) (mul_nonneg hK.le hδθ))
      _ = (2 * N * (K * d ^ e)) * ((t - s) / s) ^ θ * s ^ e := by
        rw [Real.mul_rpow hd0.le hs.le]; ring
      _ ≤ M * ((t - s) / s) ^ θ * s ^ e := by
        apply mul_le_mul_of_nonneg_right _ hse
        apply mul_le_mul_of_nonneg_right _ hδθ
        dsimp [M]
        nlinarith
  · have hrt := (hrow t ht x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs hst he.le) hN.le)
    have hrs := hrow s hs x
    have hmajor := norm_element_le_majorant μ p hp hn hmass hsym hCK r C hu γ hγ h2γr
      s t hs ht x t s 1 ht hs zero_le_one (fun z ↦ by simpa using value_le p hn s t hs ht x z)
    have hδ1 : 1 ≤ (t - s) / s := (le_div_iff₀ hs).mpr (by linarith)
    have hpow1 : 1 ≤ ((t - s) / s) ^ θ := Real.one_le_rpow hδ1 hθ.le
    have hbase : 2 * N ≤ M := by dsimp [M]; nlinarith [mul_pos hK hde]
    calc
      _ ≤ N * s ^ e + N * s ^ e := by
        simpa only [one_mul] using
          (hmajor.trans (mul_le_mul_of_nonneg_left (add_le_add hrt hrs) zero_le_one))
      _ = (2 * N) * s ^ e := by ring
      _ ≤ M * s ^ e := mul_le_mul_of_nonneg_right hbase hse
      _ ≤ M * ((t - s) / s) ^ θ * s ^ e := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hM.le hpow1) hse


omit [MeasurableSpace X] [SFinite μ] in
/-- Exact scaling of the squared time increment factor, also at equal times. -/
theorem square_time_factor (s t e θ : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    (((t - s) / s) ^ θ * s ^ e) ^ 2 =
      (t - s) ^ (2 * θ) * s ^ (2 * e - 2 * θ) := by
  have hδ : 0 ≤ (t - s) / s := div_nonneg (sub_nonneg.mpr hst) hs.le
  have h1 : (((t - s) / s) ^ θ) ^ 2 = ((t - s) / s) ^ (2 * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]
    congr 1
    ring
  have h2 : (s ^ e) ^ 2 = s ^ (2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    ring
  rw [mul_pow, h1, h2, Real.div_rpow (sub_nonneg.mpr hst) hs.le,
    div_eq_mul_inv, ← Real.rpow_neg hs.le, mul_assoc, ← Real.rpow_add hs]
  congr 2
  ring

include hp hsym hCK in
omit [SFinite μ] in
/-- The actual absolute difference is in physical L², including the true order-zero endpoint. -/
theorem memLp_two_value (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X) :
    MemLp (value p s t x) 2 μ := by
  change MemLp (fun z ↦ |p t x z - p s x z|) 2 μ
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    ((HeatRows.memLp_row μ p hp hsym hCK t ht x).sub
      (HeatRows.memLp_row μ p hp hsym hCK s hs x)).norm

/-- The true order-zero object is the original physical L² class of the absolute difference. -/
def whiteVector (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X) : Lp ℝ 2 μ :=
  (memLp_two_value μ p hp hsym hCK s t hs ht x).toLp (value p s t x)

omit [SFinite μ] in
/-- Its representative is the literal absolute difference almost everywhere. -/
theorem whiteVector_ae (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X) :
    (whiteVector μ p hp hsym hCK s t hs ht x : X → ℝ) =ᵐ[μ] value p s t x :=
  MemLp.coeFn_toLp _

include hp hn hsym hCK in
omit [SFinite μ] in
/-- Positive two-row domination controls the genuine white-endpoint norm. -/
theorem norm_whiteVector_le_majorant (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : X)
    (a b D : ℝ) (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D)
    (hbound : ∀ z, value p s t x z ≤ D * (p a x z + p b x z)) :
    ‖whiteVector μ p hp hsym hCK s t hs ht x‖ ≤
      D * (‖HeatRows.row μ p hp hsym hCK a ha x‖ +
        ‖HeatRows.row μ p hp hsym hCK b hb x‖) := by
  let fa := HeatRows.row μ p hp hsym hCK a ha x
  let fb := HeatRows.row μ p hp hsym hCK b hb x
  have hdom : ‖whiteVector μ p hp hsym hCK s t hs ht x‖ ≤ ‖D • (fa + fb)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [whiteVector_ae μ p hp hsym hCK s t hs ht x,
      Lp.coeFn_smul D (fa + fb), Lp.coeFn_add fa fb,
      HeatRows.row_ae μ p hp hsym hCK a ha x,
      HeatRows.row_ae μ p hp hsym hCK b hb x] with z hz hsm hadd hfa hfb
    rw [hz, hsm, Pi.smul_apply, hadd, Pi.add_apply, hfa, hfb, smul_eq_mul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    change |(|p t x z - p s x z|)| ≤ |D * (p a x z + p b x z)|
    rw [abs_abs,
      abs_of_nonneg (mul_nonneg hD (add_nonneg (hn a ha x z) (hn b hb x z)))]
    exact hbound z
  apply hdom.trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hD

include hp hn hmass hsym hCK hu in
/-- Positive-order absolute time differences satisfy the all-time source norm scaling. -/
theorem norm_scaling (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (θ : ℝ) (hθ : 0 < θ) (K d : ℝ) (hK : 0 < K) (hd : 1 ≤ d)
    (hweighted : ∀ s t, 0 < s → s ≤ t → t ≤ 2 * s → ∀ x z,
      value p s t x z ≤ K * ((t - s) / s) ^ θ * (p (d * t) x z + p (d * s) x z)) :
    ∃ M : ℝ, 0 < M ∧ ∀ s t, ∀ hs : 0 < s, ∀ hst : s ≤ t, ∀ x,
      ‖element μ p hp hn hmass hsym hCK r C hu γ hγ h2γr s t hs (hs.trans_le hst) x‖ ≤
        M * ((t - s) / s) ^ θ * s ^ (γ - r / 2) :=
  ⟨normCoefficient γ r C K d, normCoefficient_pos γ r C K d hK (by linarith),
    norm_scaling_fixed μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC θ hθ K d hK hd hweighted⟩

include hp hn hmass hsym hCK hu in
/-- The actual physical L² endpoint satisfies the all-time absolute-increment norm estimate. -/
theorem white_norm_scaling_fixed (hr : 0 ≤ r) (θ : ℝ) (hθ : 0 < θ)
    (K d : ℝ) (hK : 0 < K) (hd : 1 ≤ d)
    (hweighted : ∀ s t, 0 < s → s ≤ t → t ≤ 2 * s → ∀ x z,
      value p s t x z ≤ K * ((t - s) / s) ^ θ * (p (d * t) x z + p (d * s) x z))
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (x : X) :
      ‖whiteVector μ p hp hsym hCK s t hs (hs.trans_le hst) x‖ ≤
        whiteNormCoefficient r C K d * ((t - s) / s) ^ θ * s ^ (-r / 2) := by
  let N := whiteRowCoefficient r C
  have hN := whiteRowCoefficient_pos r C
  let e := -r / 2
  have hrow (a : ℝ) (ha : 0 < a) (x : X) :
      ‖HeatRows.row μ p hp hsym hCK a ha x‖ ≤ N*a^e := by
    simpa only [OriginalInverseReal.norm_ofReal, N, e, whiteRowCoefficient] using
      InverseHeatRows.identity_row_bound μ p hp hn hmass hsym r C hu hCK a ha x
  have he : e ≤ 0 := by dsimp [e]; linarith
  have hd0 : 0 < d := by linarith
  have hde : 0 < d ^ e := Real.rpow_pos_of_pos hd0 _
  let M := 2 * N * (K * d ^ e + 1)
  have hM : 0 < M := mul_pos (mul_pos two_pos hN) (by positivity)
  change _ ≤ M * _ * _
  have ht : 0 < t := hs.trans_le hst
  have hδ : 0 ≤ (t - s) / s := div_nonneg (sub_nonneg.mpr hst) hs.le
  have hδθ : 0 ≤ ((t - s) / s) ^ θ := Real.rpow_nonneg hδ _
  have hse : 0 ≤ s ^ e := Real.rpow_nonneg hs.le _
  by_cases hnear : t ≤ 2 * s
  · have hdt := mul_pos hd0 ht
    have hds := mul_pos hd0 hs
    have hrt := (hrow (d * t) hdt x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hds (mul_le_mul_of_nonneg_left hst hd0.le) he) hN.le)
    have hrs := hrow (d * s) hds x
    have hmajor := norm_whiteVector_le_majorant μ p hp hn hsym hCK
      s t hs ht x (d * t) (d * s) (K * ((t - s) / s) ^ θ) hdt hds
      (mul_nonneg hK.le hδθ) (hweighted s t hs hst hnear x)
    calc
      _ ≤ K * ((t - s) / s) ^ θ * (N * (d * s) ^ e + N * (d * s) ^ e) :=
        hmajor.trans (mul_le_mul_of_nonneg_left (add_le_add hrt hrs) (mul_nonneg hK.le hδθ))
      _ = (2 * N * (K * d ^ e)) * ((t - s) / s) ^ θ * s ^ e := by
        rw [Real.mul_rpow hd0.le hs.le]; ring
      _ ≤ M * ((t - s) / s) ^ θ * s ^ e := by
        apply mul_le_mul_of_nonneg_right _ hse
        apply mul_le_mul_of_nonneg_right _ hδθ
        dsimp [M]
        nlinarith
  · have hrt := (hrow t ht x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs hst he) hN.le)
    have hrs := hrow s hs x
    have hmajor := norm_whiteVector_le_majorant μ p hp hn hsym hCK
      s t hs ht x t s 1 ht hs zero_le_one (fun z ↦ by simpa using value_le p hn s t hs ht x z)
    have hδ1 : 1 ≤ (t - s) / s := (le_div_iff₀ hs).mpr (by linarith)
    have hpow1 : 1 ≤ ((t - s) / s) ^ θ := Real.one_le_rpow hδ1 hθ.le
    have hbase : 2 * N ≤ M := by dsimp [M]; nlinarith [mul_pos hK hde]
    calc
      _ ≤ N * s ^ e + N * s ^ e := by
        simpa only [one_mul] using
          (hmajor.trans (mul_le_mul_of_nonneg_left (add_le_add hrt hrs) zero_le_one))
      _ = (2 * N) * s ^ e := by ring
      _ ≤ M * s ^ e := mul_le_mul_of_nonneg_right hbase hse
      _ ≤ M * ((t - s) / s) ^ θ * s ^ e := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hM.le hpow1) hse


include hp hn hmass hsym hCK hu in
/-- The actual physical L² endpoint satisfies the all-time absolute-increment norm estimate. -/
theorem white_norm_scaling (hr : 0 ≤ r) (θ : ℝ) (hθ : 0 < θ)
    (K d : ℝ) (hK : 0 < K) (hd : 1 ≤ d)
    (hweighted : ∀ s t, 0 < s → s ≤ t → t ≤ 2 * s → ∀ x z,
      value p s t x z ≤ K * ((t - s) / s) ^ θ * (p (d * t) x z + p (d * s) x z)) :
    ∃ M : ℝ, 0 < M ∧ ∀ s t, ∀ hs : 0 < s, ∀ hst : s ≤ t, ∀ x,
      ‖whiteVector μ p hp hsym hCK s t hs (hs.trans_le hst) x‖ ≤
        M * ((t - s) / s) ^ θ * s ^ (-r / 2) :=
  ⟨whiteNormCoefficient r C K d, whiteNormCoefficient_pos r C K d hK (by linarith),
    white_norm_scaling_fixed μ p hp hn hmass hsym hCK r C hu hr θ hθ K d hK hd hweighted⟩

end BCCK.HeatAbsoluteTimeDifference

namespace BCCK.SourceHeatAbsoluteTimeDifference

/-- Numeric covariance-energy bound for the earlier time difference. -/
def coefficient (γ r q c C θ : ℝ) : ℝ :=
  (HeatAbsoluteTimeDifference.normCoefficient γ r C
    (SourceHeatWeightedTimeIncrement.coefficient r q c C θ)
    (HeatKernelFractionalPower.dilation q c C θ))^2

/-- Numeric physical L² energy bound for the earlier time difference. -/
def whiteCoefficient (r q c C θ : ℝ) : ℝ :=
  (HeatAbsoluteTimeDifference.whiteNormCoefficient r C
    (SourceHeatWeightedTimeIncrement.coefficient r q c C θ)
    (HeatKernelFractionalPower.dilation q c C θ))^2

theorem coefficient_pos (γ r q c C θ : ℝ)
    (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hθ : θ < 1) :
    0 < coefficient γ r q c C θ :=
  sq_pos_of_pos (HeatAbsoluteTimeDifference.normCoefficient_pos γ r C _ _
    (SourceHeatWeightedTimeIncrement.coefficient_pos r q c C θ hc hC hθ)
    (lt_of_lt_of_le zero_lt_one (HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ)))

theorem whiteCoefficient_pos (r q c C θ : ℝ)
    (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hθ : θ < 1) :
    0 < whiteCoefficient r q c C θ :=
  sq_pos_of_pos (HeatAbsoluteTimeDifference.whiteNormCoefficient_pos r C _ _
    (SourceHeatWeightedTimeIncrement.coefficient_pos r q c C θ hc hC hθ)
    (lt_of_lt_of_le zero_lt_one (HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ)))

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

include hc hC hupper in
omit [MeasurableSpace X] in
/-- The original exponential upper bound implies its uniform-time power bound. -/
theorem uniform_upper : ∀ t > 0, ∀ x z, p t x z ≤ C * t ^ (-r) := by
  intro t ht x z
  apply (hupper t ht x z).trans
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hc.le (Real.rpow_nonneg
        (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _))))
    (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))

local notation "hu" => uniform_upper p r dw q c C hc hC hupper

include k hr hq hc hC hlower hupper s in
/-- All-time absolute Sobolev increments for the given source heat and original tests. -/
theorem norm_scaling (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b, ∀ ha : 0 < a, ∀ hab : a ≤ b, ∀ x,
      ‖HeatAbsoluteTimeDifference.element μ p k.measurable k.nonneg k.mass k.symmetric
        k.chapman r C hu γ hγ h2γr a b ha (ha.trans_le hab) x‖ ≤
          M * ((b - a) / a) ^ θ * a ^ (γ - r / 2) := by
  obtain ⟨K, hK, d, hd, hweighted⟩ := SourceHeatWeightedTimeIncrement.bound
    μ p k r dw q c C hr hq hc hC hlower hupper s θ hθ hθ1
  exact HeatAbsoluteTimeDifference.norm_scaling μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu γ hγ h2γr hC.le θ hθ K d hK hd hweighted

include k hr hq hc hC hlower hupper s in
/-- The literal source squared-norm time exponent, with uniform constants and actual membership. -/
theorem norm_sq_scaling (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b, ∀ ha : 0 < a, ∀ hab : a ≤ b, ∀ x,
      ‖HeatAbsoluteTimeDifference.element μ p k.measurable k.nonneg k.mass k.symmetric
        k.chapman r C hu γ hγ h2γr a b ha (ha.trans_le hab) x‖ ^ 2 ≤
          M * (b - a) ^ (2 * θ) * a ^ (2 * γ - r - 2 * θ) := by
  obtain ⟨M, hM, hb⟩ := norm_scaling μ p k r dw q c C hr hq hc hC hlower hupper s
    γ hγ h2γr θ hθ hθ1
  refine ⟨M ^ 2, sq_pos_of_pos hM, ?_⟩
  intro a b ha hab x
  calc
    _ ≤ (M * ((b - a) / a) ^ θ * a ^ (γ - r / 2)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hb a b ha hab x)
    _ = M ^ 2 * (b - a) ^ (2 * θ) * a ^ (2 * γ - r - 2 * θ) := by
      rw [mul_assoc, mul_pow, HeatAbsoluteTimeDifference.square_time_factor a b _ θ ha hab]
      rw [show 2 * (γ - r / 2) - 2 * θ = 2 * γ - r - 2 * θ by ring]
      ring


include k hr hq hc hC hlower hupper s in
/-- Zero order is the genuine physical L² identity applied to the absolute difference. -/
theorem white_norm_sq_scaling (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b, ∀ ha : 0 < a, ∀ hab : a ≤ b, ∀ x,
      ‖HeatAbsoluteTimeDifference.whiteVector μ p k.measurable k.symmetric
        k.chapman a b ha (ha.trans_le hab) x‖ ^ 2 ≤
          M * (b - a) ^ (2 * θ) * a ^ (-r - 2 * θ) := by
  obtain ⟨K, hK, d, hd, hweighted⟩ := SourceHeatWeightedTimeIncrement.bound
    μ p k r dw q c C hr hq hc hC hlower hupper s θ hθ hθ1
  obtain ⟨M, hM, hb⟩ := HeatAbsoluteTimeDifference.white_norm_scaling μ p k.measurable
    k.nonneg k.mass k.symmetric k.chapman r C hu hr θ hθ K d hK hd hweighted
  refine ⟨M ^ 2, sq_pos_of_pos hM, ?_⟩
  intro a b ha hab x
  calc
    _ ≤ (M * ((b - a) / a) ^ θ * a ^ (-r / 2)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hb a b ha hab x)
    _ = M ^ 2 * (b - a) ^ (2 * θ) * a ^ (-r - 2 * θ) := by
      rw [mul_assoc, mul_pow, HeatAbsoluteTimeDifference.square_time_factor a b _ θ ha hab]
      rw [show 2 * (-r / 2) - 2 * θ = -r - 2 * θ by ring]
      ring

include k hr hq hc hC hlower hupper s in
theorem norm_sq_scaling_fixed (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (x : X) :
    ‖HeatAbsoluteTimeDifference.element μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hu γ hγ h2γr a b ha (ha.trans_le hab) x‖ ^ 2 ≤
        coefficient γ r q c C θ * (b - a) ^ (2 * θ) * a ^ (2 * γ - r - 2 * θ) := by
  let K := SourceHeatWeightedTimeIncrement.coefficient r q c C θ
  let d := HeatKernelFractionalPower.dilation q c C θ
  let M := HeatAbsoluteTimeDifference.normCoefficient γ r C K d
  have hK := SourceHeatWeightedTimeIncrement.coefficient_pos r q c C θ hc hC hθ1
  have hd := HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1
  have hM := HeatAbsoluteTimeDifference.normCoefficient_pos γ r C K d hK (by linarith)
  have h := HeatAbsoluteTimeDifference.norm_scaling_fixed μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ h2γr hC.le θ hθ K d hK hd
    (SourceHeatWeightedTimeIncrement.bound_fixed μ p k r dw q c C hr hq hc hC
      hlower hupper s θ hθ hθ1) a b ha hab x
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h).trans_eq ?_
  change (M * _ * _) ^ 2 = M ^ 2 * _ * _
  rw [mul_assoc, mul_pow, HeatAbsoluteTimeDifference.square_time_factor a b _ θ ha hab]
  rw [show 2 * (γ - r / 2) - 2 * θ = 2 * γ - r - 2 * θ by ring]
  ring

include k hr hq hc hC hlower hupper s in
theorem white_norm_sq_scaling_fixed (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (x : X) :
    ‖HeatAbsoluteTimeDifference.whiteVector μ p k.measurable k.symmetric
      k.chapman a b ha (ha.trans_le hab) x‖ ^ 2 ≤
        whiteCoefficient r q c C θ * (b - a) ^ (2 * θ) * a ^ (-r - 2 * θ) := by
  let K := SourceHeatWeightedTimeIncrement.coefficient r q c C θ
  let d := HeatKernelFractionalPower.dilation q c C θ
  let M := HeatAbsoluteTimeDifference.whiteNormCoefficient r C K d
  have hK := SourceHeatWeightedTimeIncrement.coefficient_pos r q c C θ hc hC hθ1
  have hd := HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1
  have hM := HeatAbsoluteTimeDifference.whiteNormCoefficient_pos r C K d hK (by linarith)
  have h := HeatAbsoluteTimeDifference.white_norm_scaling_fixed μ p k.measurable k.nonneg
    k.mass k.symmetric k.chapman r C hu hr θ hθ K d hK hd
    (SourceHeatWeightedTimeIncrement.bound_fixed μ p k r dw q c C hr hq hc hC
      hlower hupper s θ hθ hθ1) a b ha hab x
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h).trans_eq ?_
  change (M * _ * _) ^ 2 = M ^ 2 * _ * _
  rw [mul_assoc, mul_pow, HeatAbsoluteTimeDifference.square_time_factor a b _ θ ha hab]
  rw [show 2 * (-r / 2) - 2 * θ = -r - 2 * θ by ring]
  ring

include k hr hq hc hC hlower hupper s in
/-- The same original unbounded spectral inverse has the exact absolute-increment bound. -/
theorem inverse_norm_sq_scaling (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b, ∀ ha : 0 < a, ∀ hab : a ≤ b, ∀ x,
      ∃ hd : HeatResolventComplexification.ofReal μ
          (HeatAbsoluteTimeDifference.whiteVector μ p k.measurable k.symmetric
            k.chapman a b ha (ha.trans_le hab) x) ∈
        (SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ).domain,
      ‖SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ
        ⟨HeatResolventComplexification.ofReal μ
          (HeatAbsoluteTimeDifference.whiteVector μ p k.measurable k.symmetric
            k.chapman a b ha (ha.trans_le hab) x), hd⟩‖ ^ 2 ≤
        M * (b - a) ^ (2 * θ) * a ^ (2 * γ - r - 2 * θ) := by
  obtain ⟨M, hM, hb⟩ := norm_sq_scaling μ p k r dw q c C hr hq hc hC hlower hupper s
    γ hγ h2γr θ hθ hθ1
  refine ⟨M, hM, ?_⟩
  intro a b ha hab x
  dsimp only [SourceRieszSpectralAgreement.inverse, SpectralCutoffDomain.partialInverse]
  let hc0 := SourceHeatGeneratorIdentification.orbitContinuous μ p
    k.measurable k.nonneg k.mass k.symmetric r C hu s
  let f := HeatAbsoluteTimeDifference.value p a b x
  have hfm : Measurable f := HeatAbsoluteTimeDifference.measurable_value p k.measurable a b x
  have hfi : Integrable f μ := HeatAbsoluteTimeDifference.integrable_value μ p k.mass
    a b ha (ha.trans_le hab) x
  have hfb : MemLp f ∞ μ := HeatAbsoluteTimeDifference.memLp_top_value μ p k.measurable
    k.nonneg r C hu a b ha (ha.trans_le hab) x
  have heVec : RieszOriginalInverseTests.vector μ f hfi hfb =
      HeatAbsoluteTimeDifference.whiteVector μ p k.measurable k.symmetric
        k.chapman a b ha (ha.trans_le hab) x := by
    apply Lp.ext
    exact (RieszOriginalInverseTests.vector_ae μ f hfi hfb).trans
      (HeatAbsoluteTimeDifference.whiteVector_ae μ p k.measurable k.symmetric
        k.chapman a b ha (ha.trans_le hab) x).symm
  have hi := RieszOriginalInverseTests.inverse_eq_transform μ p k.measurable k.nonneg k.mass
    k.symmetric r C hu hc0 k.chapman γ hγ (by linarith) f hfm hfi hfb
  simp only [heVec] at hi
  obtain ⟨hd, heq⟩ := hi
  refine ⟨hd, ?_⟩
  change ‖SpectralCutoffDomain.inverse μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc0 k.chapman γ hγ _‖ ^ 2 ≤ _
  rw [heq, OriginalInverseReal.norm_ofReal]
  have htst : RieszOriginalInverseTests.test μ p k.measurable k.nonneg k.mass k.symmetric
      r C hu k.chapman γ hγ (by linarith) f hfm hfi hfb =
        HeatAbsoluteTimeDifference.test μ p k.measurable k.nonneg k.mass k.symmetric
          k.chapman r C hu γ hγ h2γr a b ha (ha.trans_le hab) x := Subtype.ext rfl
  rw [htst, ← RieszSobolev.realization_embed,
    (RieszSobolev.realization μ γ p k.measurable).norm_map]
  exact hb a b ha hab x

end BCCK.SourceHeatAbsoluteTimeDifference
