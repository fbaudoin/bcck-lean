module
public import BCCK.GasketCanonicalSemigroup
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Row mass from semigroup conservativeness and the kernel composition law -/

@[expose] public section
open Filter MeasureTheory Set
open scoped BCCK.GasketDilationSpace ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

namespace BCCK.GasketKernelMassAE
open GasketDilationSpace GasketNormalizedMeasure

local notation "ν" => normalized
local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "T" => GasketCanonicalSemigroup.operator
local notation "p" => GasketHeatKernel.kernel S

local instance : SigmaFinite ν := GasketNormalizedMeasure.sigmaFinite

/-- The row mass as a nonnegative extended integral. -/
def rowMass (t : ℝ) (x : Space) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (p t x y) ∂ν

theorem measurable_pair (t : ℝ) :
    Measurable (fun z : Space × Space ↦ ENNReal.ofReal (p t z.1 z.2)) :=
  ENNReal.continuous_ofReal.measurable.comp
    ((GasketHeatKernel.measurable_kernel S).comp (measurable_const.prodMk measurable_id))

theorem measurable_rowMass (t : ℝ) : Measurable (rowMass t) :=
  Measurable.lintegral_prod_right (measurable_pair t)

/-- The integral of a row over a finite-measure set is the corresponding
semigroup value, almost everywhere in the starting point. -/
private theorem indicator_row (t : ℝ) (ht : 0 < t) (s : Set Space) (hs : MeasurableSet s)
    (hfin : ν s < ∞) :
    let f := (memLp_indicator_const (2:ℝ≥0∞) hs.nullMeasurableSet (1:ℝ)
      (.inr hfin.ne)).toLp (s.indicator (fun _ ↦ 1))
    (fun x ↦ ∫⁻ y in s, ENNReal.ofReal (p t x y) ∂ν) =ᵐ[ν]
      (fun x ↦ ENNReal.ofReal (T t.toNNReal f x)) := by
  let i := s.indicator (fun _ : Space ↦ (1:ℝ))
  let hi := memLp_indicator_const (2:ℝ≥0∞) hs.nullMeasurableSet (1:ℝ) (.inr hfin.ne)
  let f := hi.toLp i
  change (fun x ↦ ∫⁻ y in s, ENNReal.ofReal (p t x y) ∂ν) =ᵐ[ν]
    (fun x ↦ ENNReal.ofReal (T t.toNNReal f x))
  obtain ⟨C, hC, hbound⟩ := GasketHeatKernel.uniform_abs_bound S
  let : IsFiniteMeasure ((ν).restrict s) := ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  filter_upwards [GasketHeatKernel.operator_ae S t ht f] with x hx
  have hpx : Measurable (p t x) :=
    ((GasketHeatKernel.continuous_slice S t ht).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hI : Integrable (p t x) ((ν).restrict s) :=
    (integrable_const (C * t^(-GasketDimensions.hausdorff/GasketDimensions.walk))).mono'
      hpx.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact hbound t ht x y)
  have hIp : ∫ y, p t x y * (f : Space → ℝ) y ∂ν = ∫ y in s, p t x y ∂ν := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with y hy
    rw [hy]
    by_cases hys : y ∈ s <;> simp [hys]
  change T t.toNNReal f x = (∫ y, p t x y * (f : Space → ℝ) y ∂ν) at hx
  rw [hx, hIp, ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall (GasketHeatKernel.nonnegative_kernel S t ht x))]

/-- Conservation on nonnegative test functions gives unit row mass almost everywhere. -/
theorem rowMass_ae_one (t : ℝ) (ht : 0 < t) :
    rowMass t =ᵐ[ν] fun _ ↦ 1 := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_rowMass t) measurable_const
  intro s hs hfin
  let i := s.indicator (fun _ : Space ↦ (1:ℝ))
  let hi := memLp_indicator_const (2:ℝ≥0∞) hs.nullMeasurableSet (1:ℝ) (.inr hfin.ne)
  let f := hi.toLp i
  let : IsFiniteMeasure ((ν).restrict s) := ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  have hF1 : Integrable (f : Space → ℝ) ν :=
    (integrable_congr hi.coeFn_toLp).mpr ((integrable_indicator_iff hs).mpr (integrable_const 1))
  have hFpos : ∀ᵐ x ∂ν, 0 ≤ f x := hi.coeFn_toLp.mono fun x hx ↦ by
    rw [hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  obtain ⟨hTI, hmass⟩ := GasketCanonicalSemigroup.preserves_mass t.toNNReal f hFpos hF1
  have hTpos := GasketCanonicalSemigroup.positive t.toNNReal f hFpos
  have hFmass : ∫ x, f x ∂ν = (ν s).toReal := by
    rw [integral_congr_ae hi.coeFn_toLp]
    exact integral_indicator_one hs
  calc
    (∫⁻ x in s, rowMass t x ∂ν) =
        ∫⁻ x in s, ∫⁻ y, ENNReal.ofReal (p t y x) ∂ν ∂ν := by
      simp only [rowMass, GasketHeatKernel.symmetric_kernel S t]
    _ = ∫⁻ y, ∫⁻ x in s, ENNReal.ofReal (p t y x) ∂ν ∂ν :=
      lintegral_lintegral_swap
        (((measurable_pair t).comp measurable_swap).aemeasurable)
    _ = ∫⁻ y, ENNReal.ofReal (T t.toNNReal f y) ∂ν :=
      lintegral_congr_ae (indicator_row t ht s hs hfin)
    _ = ∫⁻ y in s, (1:ℝ≥0∞) ∂ν := by
      rw [← ofReal_integral_eq_lintegral_ofReal hTI hTpos, hmass, hFmass,
        ENNReal.ofReal_toReal hfin.ne]
      simp

private theorem transport_mass (q : ℝ → Space → Space → ℝ) (s t : ℝ)
    (hq : ∀ u, Measurable (fun z : Space × Space ↦ ENNReal.ofReal (q u z.1 z.2)))
    (hns : ∀ x y, 0 ≤ q s x y) (hnt : ∀ x y, 0 ≤ q t x y)
    (hCK : ∀ x y, Integrable (fun z ↦ q s x z * q t z y) ν ∧
      (∫ z, q s x z * q t z y ∂ν) = q (s+t) x y)
    (hMass : (fun z ↦ ∫⁻ y, ENNReal.ofReal (q t z y) ∂ν) =ᵐ[ν] fun _ ↦ 1)
    (x : Space) :
    (∫⁻ y, ENNReal.ofReal (q (s+t) x y) ∂ν) = ∫⁻ y, ENNReal.ofReal (q s x y) ∂ν := by
  have hqx : Measurable (fun z ↦ ENNReal.ofReal (q s x z)) :=
    (hq s).comp (measurable_const.prodMk measurable_id)
  have hmeas : Measurable
      (fun z : Space × Space ↦ ENNReal.ofReal (q s x z.2) * ENNReal.ofReal (q t z.2 z.1)) :=
    (hqx.comp measurable_snd).mul ((hq t).comp measurable_swap)
  calc
    (∫⁻ y, ENNReal.ofReal (q (s+t) x y) ∂ν) =
        ∫⁻ y, ∫⁻ z, ENNReal.ofReal (q s x z) * ENNReal.ofReal (q t z y) ∂ν ∂ν := by
      apply lintegral_congr
      intro y
      obtain ⟨hI, heq⟩ := hCK x y
      rw [← heq, ofReal_integral_eq_lintegral_ofReal hI
        (Eventually.of_forall fun z ↦ mul_nonneg (hns x z) (hnt z y))]
      exact lintegral_congr (fun z ↦ ENNReal.ofReal_mul (hns x z))
    _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (q s x z) * ENNReal.ofReal (q t z y) ∂ν ∂ν :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ z, ENNReal.ofReal (q s x z) *
        (∫⁻ y, ENNReal.ofReal (q t z y) ∂ν) ∂ν := by
      apply lintegral_congr
      intro z
      exact lintegral_const_mul _ ((hq t).comp (measurable_const.prodMk measurable_id))
    _ = ∫⁻ y, ENNReal.ofReal (q s x y) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hMass] with z hz
      change (∫⁻ y, ENNReal.ofReal (q t z y) ∂ν) = 1 at hz
      rw [hz, mul_one]

/-- Positive-time composition transports unit mass almost everywhere into an
exact relation between the row masses at two positive times, for every point. -/
theorem rowMass_add (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : Space) :
    rowMass (s+t) x = rowMass s x :=
  transport_mass p s t measurable_pair
    (GasketHeatKernel.nonnegative_kernel S s hs) (GasketHeatKernel.nonnegative_kernel S t ht)
    (GasketHeatKernel.chapman_kolmogorov S s t hs ht) (rowMass_ae_one t ht) x

private theorem lintegral_le_one_at_every_point (q : Space → Space → ℝ≥0∞)
    (hc : Continuous (fun z : Space × Space ↦ q z.1 z.2))
    (hmass : (fun z ↦ ∫⁻ y, q z y ∂ν) =ᵐ[ν] fun _ ↦ 1) (x : Space) :
    (∫⁻ y, q x y ∂ν) ≤ 1 := by
  let : Measure.IsOpenPosMeasure ν := GasketInfiniteEnergyDomain.openPos
  have hd : Dense {z : Space | (∫⁻ y, q z y ∂ν) = 1} := Measure.dense_of_ae hmass
  obtain ⟨a, ha, hax⟩ := mem_closure_iff_seq_limit.mp (hd x)
  have hseq (y : Space) : Tendsto (fun n ↦ q (a n) y) atTop (𝓝 (q x y)) := by
    have hpair : Continuous (fun z : Space ↦ (z, y)) := continuous_id.prodMk continuous_const
    have hcy : Continuous (fun z : Space ↦ q z y) := hc.comp hpair
    exact (hcy.continuousAt.tendsto).comp hax
  have hmeas (n : ℕ) : AEMeasurable (fun y ↦ q (a n) y) ν :=
    (hc.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hfatou := lintegral_liminf_le' (μ := ν) (u := atTop) hmeas
  simp only [(fun y ↦ (hseq y).liminf_eq)] at hfatou
  have hmassLim : Tendsto (fun n ↦ ∫⁻ y, q (a n) y ∂ν) atTop (𝓝 1) := by
    change ∀ n, (∫⁻ y, q (a n) y ∂ν) = 1 at ha
    simpa only [ha] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:ℝ≥0∞)) atTop (𝓝 1))
  exact hfatou.trans_eq hmassLim.liminf_eq

/-- Spatial continuity and full support give subprobability mass at every point. -/
theorem rowMass_le_one (t : ℝ) (ht : 0 < t) (x : Space) :
    rowMass t x ≤ 1 := by
  have hcont : Continuous (fun z : Space × Space ↦ p t z.1 z.2) :=
    GasketHeatKernel.continuous_slice S t ht
  have hcont' : Continuous (fun z : Space × Space ↦ ENNReal.ofReal (p t z.1 z.2)) :=
    ENNReal.continuous_ofReal.comp hcont
  exact lintegral_le_one_at_every_point (fun a b ↦ ENNReal.ofReal (p t a b))
    hcont' (rowMass_ae_one t ht) x

end BCCK.GasketKernelMassAE
