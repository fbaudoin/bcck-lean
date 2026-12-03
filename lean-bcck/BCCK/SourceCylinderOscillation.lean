module
public import BCCK.SourceKilledProfile
public import BCCK.SourceCylinderMinorization

/-! Pointwise oscillation reduction of the actual original bounded heat profiles.
The structural factor precedes every cylinder and every bounded Borel observable. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceCylinderOscillation
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

variable (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cV*a^dh) ≤ μ (Metric.ball x a))
  (hvolU : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp


local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
local notation "HD" => SourceBallHuntDensityMeasurable.density μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HN" => SourceBallHuntDensityMeasurable.nonneg μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HM" => SourceBallHuntDensityMeasurable.measurable_full μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU


include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- The actual original heat profile contracts on the smaller backward cylinder.
The source LLE and both actual supermeans are derived, not supplied as premises. -/
theorem step {I : Type*} (hr : 0 ≤ r) (hdim : dw*r = dh) (hCV : 0 < CV)
    (heat : SourceHeatKernelProperties.Properties μ p) :
    ∃ ε δ ρ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1/4 ∧ 0 < ε^dw - δ^dw ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (z : X) (R : ℝ), 0 < R → ∀ ξ > 0,
        ∀ (g : X → ℝ), Measurable g → (∀ y, 0 ≤ g y) →
        ∀ L ≥ 0, (∀ y, ‖g y‖ ≤ L) → ∀ m M,
        (∀ s ∈ Icc ξ (ξ+(ε*R)^dw), ∀ y, dist y z < R →
          m ≤ HeatInitialProfile.value μ p g s y ∧ HeatInitialProfile.value μ p g s y ≤ M) →
        ∀ (τ : I → ℝ≥0) (χ : I → X),
          (∀ i, (ε*R)^dw - (δ*R)^dw ≤ (τ i : ℝ)) →
          (∀ i, (τ i : ℝ) ≤ (ε*R)^dw) → (∀ i, dist (χ i) z ≤ δ*R) →
          ∀ i j, |HeatInitialProfile.value μ p g (ξ+τ i) (χ i) -
            HeatInitialProfile.value μ p g (ξ+τ j) (χ j)| ≤ ρ*(M-m) := by
  obtain ⟨ε,δ,a₀,hε,hε1,hδ,hδ1,hgap,ha₀,hbound⟩ :=
    SourceCylinderMinorization.bound μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hr dh hdim
  let V := cV*δ^dh
  let W := CV*δ^dh
  have hV : 0 < V := mul_pos hcV (Real.rpow_pos_of_pos hδ _)
  have hW : 0 < W := mul_pos hCV (Real.rpow_pos_of_pos hδ _)
  let a := min a₀ (1/(2*(W+V)))
  have ha : 0 < a := lt_min ha₀ (one_div_pos.mpr (mul_pos two_pos (add_pos hW hV)))
  have haU : a*(2*(W+V)) ≤ 1 :=
    (le_div_iff₀ (mul_pos two_pos (add_pos hW hV))).mp (min_le_right _ _)
  let ρ := 1-a*V
  have hρ : 0 < ρ ∧ ρ < 1 := by
    dsimp only [ρ]
    constructor <;> nlinarith [mul_pos ha hV, mul_pos ha hW]
  refine ⟨ε,δ,ρ,hε,hε1,hδ,hδ1,hgap,hρ.1,hρ.2,?_⟩
  intro z R hR ξ hξ g hg hgn L hL hgb m M hregion τ χ hlo hhi hχ i j
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite z dh CV hvolU
  let B₀ := Metric.ball z (R/2)
  let E := Metric.ball z (δ*R)
  let μB := μ.restrict B₀
  have hB : MeasurableSet B₀ := measurableSet_ball
  have hE : MeasurableSet E := measurableSet_ball
  have hBF : μ B₀ < ⊤ := (hvolU z (R/2) (half_pos hR)).trans_lt ENNReal.ofReal_lt_top
  let : IsFiniteMeasure μB := ⟨by simpa only [μB, Measure.restrict_apply_univ] using hBF⟩
  have hEB : E ⊆ B₀ := by
    intro y hy
    change dist y z < R/2
    change dist y z < δ*R at hy
    nlinarith
  have hME : μB E = μ E := by
    change μ.restrict B₀ E = μ E
    rw [Measure.restrict_apply hE, Set.inter_eq_left.mpr hEB]
  have hEF : μ E < ⊤ := by rw [← hME]; exact measure_lt_top μB E
  let f := HeatInitialProfile.value μ p g ξ
  have hfm : Measurable f := (HeatInitialProfile.measurable_value μ p heat.measurable g hg).comp
    (measurable_const.prodMk measurable_id)
  have hfb (y : X) : ‖f y‖ ≤ L := HeatBoundedProfileSemigroup.norm_le μ p heat g L hgb ξ hξ y
  have hfi : Integrable f μB :=
    Integrable.of_bound hfm.aestronglyMeasurable.restrict L (ae_of_all _ hfb)
  have hmax : 0 ≤ (ε*R)^dw := Real.rpow_nonneg (mul_pos hε hR).le _
  have hbounds : ∀ᵐ y ∂μB, m ≤ f y ∧ f y ≤ M := by
    filter_upwards [ae_restrict_mem hB] with y hy
    apply hregion ξ ⟨le_rfl, le_add_of_nonneg_right hmax⟩ y
    change dist y z < R/2 at hy
    linarith
  have hMm : 0 ≤ M-m := by
    have hz := hregion ξ ⟨le_rfl, le_add_of_nonneg_right hmax⟩ z (by simpa using hR)
    linarith
  have hτ (i : I) : 0 < τ i := by
    have hpos : 0 < (ε*R)^dw - (δ*R)^dw := by
      rw [Real.mul_rpow hε.le hR.le, Real.mul_rpow hδ.le hR.le]
      nlinarith [mul_pos hgap (Real.rpow_pos_of_pos hR dw)]
    exact hpos.trans_le (hlo i)
  have hinside (i : I) : dist (χ i) z < R/2 := by
    have hh := hχ i
    nlinarith
  let U (i : I) := HeatInitialProfile.value μ p g (ξ+τ i) (χ i)
  let K (i : I) (y : X) := F z (R/2) (τ i) (χ i) y
  have hIntegral (i : I) (b : X → ℝ) :
      (∫ y, K i y*b y ∂μB) = ∫ y, K i y*b y ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hxB : χ i ∈ Metric.ball z (R/2) := hinside i
    change y ∉ Metric.ball z (R/2) at hy
    simp only [K, SourceBallHuntDensityMeasurable.kernel,
      Set.indicator_of_mem hxB, Set.indicator_of_notMem hy, zero_mul]
  have hcmp (i : I) :
      (∫ y, K i y*(f y-m) ∂μB) ≤ U i-m ∧
        (∫ y, K i y*(M-f y) ∂μB) ≤ M-U i := by
    rw [hIntegral i, hIntegral i]
    apply SourceKilledProfile.comparison μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr heat
      z (χ i) (R/2) (hinside i) g hg hgn L hL hgb ξ hξ (τ i) (hτ i) m M
    intro s hs y hy
    apply hregion s ⟨hs.1, hs.2.trans (add_le_add le_rfl (hhi i))⟩ y
    linarith
  have hil (i : I) : Integrable (fun y ↦ K i y*(f y-m)) μB :=
    (SourceKilledProfile.pairing μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z (R/2) (τ i) (hτ i) (χ i)
      (fun y ↦ f y-m) (by fun_prop) (L+‖m‖)
      (fun y ↦ (norm_sub_le _ _).trans (add_le_add (hfb y) le_rfl))).1.integrableOn
  have hih (i : I) : Integrable (fun y ↦ K i y*(M-f y)) μB :=
    (SourceKilledProfile.pairing μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z (R/2) (τ i) (hτ i) (χ i)
      (fun y ↦ M-f y) (by fun_prop) (‖M‖+L)
      (fun y ↦ (norm_sub_le _ _).trans (add_le_add le_rfl (hfb y)))).1.integrableOn
  have hkm (i : I) : ∀ᵐ y ∂μB.restrict E, a*R^(-dh) ≤ K i y := by
    filter_upwards [ae_restrict_mem hE] with y hy
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos hR _).le).trans
    exact hbound z R hR (χ i) y (hχ i) hy.le (τ i) (hlo i) (hhi i)
  have hcon := OscillationMinorization.contraction_of_kernels μB hE
    (measure_lt_top μB E) f hfi.integrableOn m M (a*R^(-dh))
    (hbounds.mono (fun _ hy ↦ hy.1)) (hbounds.mono (fun _ hy ↦ hy.2)) U K
    (fun i ↦ ae_of_all _ (HN hr z (R/2) (τ i) (hτ i) (χ i))) hkm hil hih
    (fun i ↦ (hcmp i).1) (fun i ↦ (hcmp i).2) i j
  have hvol : cV*(δ*R)^dh ≤ (μ E).toReal := by
    have hh := ENNReal.toReal_mono hEF.ne (hvolL z (δ*R) (mul_pos hδ hR))
    simpa only [ENNReal.toReal_ofReal (mul_pos hcV (Real.rpow_pos_of_pos (mul_pos hδ hR) dh)).le]
      using hh
  have hmass : a*V ≤ a*R^(-dh)*(μB E).toReal := by
    rw [hME]
    have hh := mul_le_mul_of_nonneg_left hvol (mul_pos ha (Real.rpow_pos_of_pos hR (-dh))).le
    have he : a*R^(-dh)*(cV*(δ*R)^dh) = a*V := by
      rw [Real.mul_rpow hδ.le hR.le]
      calc
        _ = a*V*(R^(-dh)*R^dh) := by dsimp only [V]; ring
        _ = a*V := by rw [← Real.rpow_add hR]; simp
    rwa [he] at hh
  exact hcon.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hmass 1) hMm)

end BCCK.SourceCylinderOscillation
