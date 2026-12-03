module

public import BCCK.HeatInverseSmoothing

/-! # Exact original inverse norms of genuine positive-time heat rows

The actual half-time heat row has original L¹ norm one, and CK identifies its
heat evolution with the full row. Uniform spectral smoothing therefore gives
the source row estimate. The zero-order identity case is kept separate.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.InverseHeatRows

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)


local notation "P" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu
local notation "row" => HeatRows.row μ p hp hsym hCK

omit [SFinite μ] in
include hmass in
/-- Every actual original positive-time heat row is integrable in the original measure. -/
theorem integrable_row (t : ℝ) (ht : 0 < t) (x : X) :
    Integrable (row t ht x : X → ℝ) μ :=
  (HeatL2Operator.integrable_kernel_row μ (p t) (hmass t ht) x).congr
    (HeatRows.row_ae μ p hp hsym hCK t ht x).symm

omit [SFinite μ] in
include hn hmass in
/-- The actual original L¹ norm of every positive-time row is exactly one. -/
theorem lpNorm_row_one (t : ℝ) (ht : 0 < t) (x : X) :
    lpNorm (row t ht x : X → ℝ) 1 μ = 1 := by
  rw [lpNorm_one_eq_integral_norm
    (integrable_row μ p hp hmass hsym hCK t ht x).aestronglyMeasurable]
  calc
    _ = ∫ y, p t x y ∂μ := by
      apply integral_congr_ae
      filter_upwards [HeatRows.row_ae μ p hp hsym hCK t ht x] with y hy
      rw [hy, Real.norm_eq_abs, abs_of_nonneg (hn t ht x y)]
    _ = 1 := hmass t ht x

/-- Actual CK on the original L² rows gives the exact heat-row time shift. -/
theorem evolution_row (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (x : X) :
    P a (row t ht x) = row (a + t) (add_pos ha ht) x := by
  rw [HeatL2Decay.evolution_of_pos μ p hp hn hmass hsym r C hu ha]
  apply Lp.ext
  filter_upwards [HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu a ha (row t ht x),
    HeatRows.row_ae μ p hp hsym hCK (a + t) (add_pos ha ht) x] with y hP hrow
  rw [hP, hrow]
  calc
    _ = ∫ z, p a y z * p t z x ∂μ := by
      apply integral_congr_ae
      filter_upwards [HeatRows.row_ae μ p hp hsym hCK t ht x] with z hz
      rw [hz, hsym t x z]
    _ = p (a + t) y x := (hCK a ha t ht y x).2
    _ = p (a + t) x y := hsym (a + t) y x

/-- The structural positive-order row coefficient is independent of spatial point and time. -/
def rowConstant (γ r C : ℝ) : ℝ :=
  HeatInverseSmoothing.smoothingConstant γ r C / 2 ^ (γ - r / 2)

/-- This exact source coefficient is positive throughout the original positive order range. -/
theorem rowConstant_pos (γ r C : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2) :
    0 < rowConstant γ r C := div_pos
      (HeatInverseSmoothing.smoothingConstant_pos γ r C hγ hγr)
      (Real.rpow_pos_of_pos (by norm_num) _)

/-- Every genuine heat row is in the actual original inverse domain, with the uniform row bound. -/
theorem inverse_row_bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (t : ℝ) (ht : 0 < t) (x : X) :
    ∃ hd : HeatResolventComplexification.ofReal μ (row t ht x) ∈
        SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      ‖SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
        ⟨HeatResolventComplexification.ofReal μ (row t ht x), hd⟩‖ ≤
          rowConstant γ r C * t ^ (γ - r / 2) := by
  have hhalf : 0 < t / 2 := half_pos ht
  have he : P (t / 2) (row (t / 2) hhalf x) = row t ht x := by
    simpa only [add_halves] using evolution_row μ p hp hn hmass hsym r C hu hCK
      (t / 2) (t / 2) hhalf hhalf x
  have hb0 := HeatInverseSmoothing.inverse_heat_bound μ p hp hn hmass hsym r C hu hc hCK
    γ hγ hγr (row (t / 2) hhalf x)
    (integrable_row μ p hp hmass hsym hCK (t / 2) hhalf x) (t / 2) hhalf
  simp only [he] at hb0
  obtain ⟨hd, hb⟩ := hb0
  rw [lpNorm_row_one μ p hp hn hmass hsym hCK, mul_one,
    Real.div_rpow ht.le (by norm_num)] at hb
  refine ⟨hd, ?_⟩
  convert hb using 1
  dsimp only [rowConstant]
  ring

/-- The same explicit coefficient works simultaneously at all points and all positive times. -/
theorem uniform_positive_bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2) :
    ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ x : X,
      ∃ hd : HeatResolventComplexification.ofReal μ (row t ht x) ∈
          SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
        ‖SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
          ⟨HeatResolventComplexification.ofReal μ (row t ht x), hd⟩‖ ≤
            Cγ * t ^ (γ - r / 2) :=
  ⟨rowConstant γ r C, rowConstant_pos γ r C hγ hγr,
    inverse_row_bound μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr⟩

include hn hmass hu in
/-- Zero order is the genuine identity on original heat-row vectors, with its structural bound. -/
theorem identity_row_bound (t : ℝ) (ht : 0 < t) (x : X) :
    ‖HeatResolventComplexification.ofReal μ (row t ht x)‖ ≤
      (HeatInverseSmoothing.heatConstant r C / 2 ^ (-r / 2)) * t ^ (-r / 2) := by
  have hhalf : 0 < t / 2 := half_pos ht
  have he : P (t / 2) (row (t / 2) hhalf x) = row t ht x := by
    simpa only [add_halves] using evolution_row μ p hp hn hmass hsym r C hu hCK
      (t / 2) (t / 2) hhalf hhalf x
  have hb := HeatInverseSmoothing.norm_heat_le μ p hp hn hmass hsym r C hu hCK
    (row (t / 2) hhalf x) (integrable_row μ p hp hmass hsym hCK (t / 2) hhalf x)
    (t / 2) hhalf
  rw [he, lpNorm_row_one μ p hp hn hmass hsym hCK, mul_one,
    Real.div_rpow ht.le (by norm_num)] at hb
  rw [OriginalInverseReal.norm_ofReal]
  convert hb using 1
  ring

include hn hmass hu in
/-- The true zero-order identity estimate is uniform over all original rows and positive times. -/
theorem uniform_zero_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ x : X,
    ‖HeatResolventComplexification.ofReal μ (row t ht x)‖ ≤ C₀ * t ^ (-r / 2) :=
  ⟨HeatInverseSmoothing.heatConstant r C / 2 ^ (-r / 2),
    div_pos (HeatInverseSmoothing.heatConstant_pos r C) (Real.rpow_pos_of_pos (by norm_num) _),
    identity_row_bound μ p hp hn hmass hsym r C hu hCK⟩

/-- The actual common spectral inverse of a genuine heat row, with domain membership proved. -/
def inverseRow (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2) (t : ℝ) (ht : 0 < t) (x : X) :
    Lp ℂ 2 μ :=
  SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
    ⟨HeatResolventComplexification.ofReal μ (row t ht x),
      Classical.choose (inverse_row_bound μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr t ht x)⟩

/-- Its norm bound is uniform in both the actual row point and the positive time. -/
theorem norm_inverseRow_le (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (t : ℝ) (ht : 0 < t) (x : X) :
    ‖inverseRow μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr t ht x‖ ≤
      rowConstant γ r C * t ^ (γ - r / 2) :=
  Classical.choose_spec (inverse_row_bound μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr t ht x)

/-- The literal source supremum is bounded, on every nonempty original spatial space. -/
theorem iSup_norm_inverseRow_le [Nonempty X] (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (t : ℝ) (ht : 0 < t) :
    (⨆ x : X, ‖inverseRow μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr t ht x‖) ≤
      rowConstant γ r C * t ^ (γ - r / 2) :=
  ciSup_le (norm_inverseRow_le μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr t ht)

end BCCK.InverseHeatRows

namespace BCCK.SourceInverseHeatRows
open HeatResolventComplexification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "hc" => SourceHeatGeneratorIdentification.orbitContinuous μ p
  k.measurable k.nonneg k.mass k.symmetric r C hu s
local notation "row" => HeatRows.row μ p k.measurable k.symmetric k.chapman

/-- The given original source inverse has the uniform positive-order heat-row estimate. -/
theorem uniform_positive_bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2) :
    ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ x : X,
      ∃ hd : ofReal μ (row t ht x) ∈
          (SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ).domain,
        ‖SourceRieszSpectralAgreement.inverse μ p k r C hu s γ hγ
          ⟨ofReal μ (row t ht x), hd⟩‖ ≤ Cγ * t ^ (γ - r / 2) := by
  change ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ x : X,
    ∃ hd : ofReal μ (row t ht x) ∈ SpectralCutoffDomain.domain μ p
        k.measurable k.nonneg k.mass k.symmetric r C hu hc k.chapman γ hγ,
      ‖SpectralCutoffDomain.inverse μ p k.measurable k.nonneg k.mass k.symmetric
        r C hu hc k.chapman γ hγ ⟨ofReal μ (row t ht x), hd⟩‖ ≤ Cγ * t ^ (γ - r / 2)
  exact InverseHeatRows.uniform_positive_bound μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman γ hγ hγr

include hu in
/-- The original zero-order convention is the true identity, with its uniform row estimate. -/
theorem uniform_zero_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ x : X,
    ‖ofReal μ (row t ht x)‖ ≤ C₀ * t ^ (-r / 2) :=
  InverseHeatRows.uniform_zero_bound μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu k.chapman

/-- The literal original source supremum estimate, with the coefficient chosen before time. -/
theorem uniform_positive_sup [Nonempty X] (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2) :
    ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ t : ℝ, ∀ ht : 0 < t,
      (⨆ x : X, ‖InverseHeatRows.inverseRow μ p k.measurable k.nonneg k.mass k.symmetric
        r C hu hc k.chapman γ hγ hγr t ht x‖) ≤ Cγ * t ^ (γ - r / 2) :=
  ⟨InverseHeatRows.rowConstant γ r C, InverseHeatRows.rowConstant_pos γ r C hγ hγr,
    InverseHeatRows.iSup_norm_inverseRow_le μ p k.measurable k.nonneg k.mass k.symmetric
      r C hu hc k.chapman γ hγ hγr⟩

include hu in
/-- The true zero-order source identity satisfies the literal uniform supremum estimate. -/
theorem uniform_zero_sup [Nonempty X] : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ t : ℝ, ∀ ht : 0 < t,
    (⨆ x : X, ‖ofReal μ (row t ht x)‖) ≤ C₀ * t ^ (-r / 2) := by
  obtain ⟨C₀, hC₀, hb⟩ := uniform_zero_bound μ p k r C hu
  exact ⟨C₀, hC₀, fun t ht ↦ ciSup_le (hb t ht)⟩

end BCCK.SourceInverseHeatRows
