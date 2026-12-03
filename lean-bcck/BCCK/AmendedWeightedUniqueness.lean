module

public import BCCK.ColoredBoundedUniqueness
public import BCCK.ColoredBoundedRestart
public import BCCK.WhiteBoundedRestart
public import BCCK.WhiteMildCompetitor

/-! # The revised weighted-supremum uniqueness proof on the actual mild class -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

namespace BCCK.AmendedWeightedUniqueness

variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]

private def positiveField (u : (ℝ≥0 × X) × Ω → ℝ) (q : (ℝ × Ω) × X) : ℝ :=
  if 0 < q.1.1 then u ((q.1.1.toNNReal, q.2), q.1.2) else 0

private def window (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (b : ℝ≥0)
    (u : (ℝ≥0 × X) × Ω → ℝ) (hm : Measurable u)
    (ha : ∀ t x, AEStronglyMeasurable[ℱ t] (fun ω ↦ u ((t, x), ω)) P)
    (hi : ∀ t x, MemLp (fun ω ↦ u ((t, x), ω)) 2 P)
    (hb : ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ b → ∀ x, ∫ ω, u ((t, x), ω) ^ 2 ∂P ≤ M) :
    BoundedRestartField.Field (X := X) P ℱ 0 b where
  value := positiveField u
  measurable_value := by
    have hq : Measurable (fun q : (ℝ × Ω) × X ↦ ((q.1.1.toNNReal, q.2), q.1.2)) :=
      ((measurable_real_toNNReal.comp measurable_fst.fst).prodMk measurable_snd).prodMk
        measurable_fst.snd
    exact (hm.comp hq).ite (measurableSet_lt measurable_const measurable_fst.fst) measurable_const
  adapted_value := fun t x ↦ by
    by_cases ht : 0 < t
    · simpa only [positiveField, ite_eq_left ht] using ha t.toNNReal x
    · simpa only [positiveField, ite_eq_right ht] using
        (aestronglyMeasurable_const (m := ℱ t.toNNReal) (b := (0 : ℝ)) (μ := P))
  zero_before := fun _ h _ _ ↦ ite_eq_right (not_lt.mpr h)
  square_memLp := fun t ht x ↦ by simpa only [positiveField, ite_eq_left ht.1] using hi t.toNNReal x
  bounded_second := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro t ht x
    simp only [positiveField, ite_eq_left ht.1]
    exact (hM t.toNNReal (Real.toNNReal_pos.mpr ht.1)
      (by exact_mod_cast (Real.coe_toNNReal t ht.1.le).le.trans ht.2) x).trans (le_max_left _ _)

omit [MeasurableSpace X] mΩ in
private theorem integrand_window (p : ℝ → X → X → ℝ) (u : (ℝ≥0 × X) × Ω → ℝ)
    (T : ℝ≥0) (x : X) :
    WhiteMildCompetitor.integrand p u T x =
      RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) (positiveField u) := by
  funext q
  by_cases hq : q.1.1 ∈ Ioo (0 : ℝ) T
  · simp only [WhiteMildCompetitor.integrand, RandomCovarianceEnergy.temporalWeighted,
      positiveField, ite_eq_left hq.1]
  · simp only [WhiteMildCompetitor.integrand, RandomCovarianceEnergy.temporalWeighted,
      AdditiveHeatConvolution.kernel, ite_eq_right hq, zero_mul]

omit mΩ in
private theorem heatInitial_zero_start (μ : Measure X) (p : ℝ → X → X → ℝ) (f : X → ℝ)
    (t : ℝ) (ht : 0 < t) (x : X) (ω : Ω) :
    HeatInitialProfile.value μ p f t x =
      BoundedRestartField.heatInitial μ p (fun q : X × Ω ↦ f q.1) 0 t x ω := by
  simp only [HeatInitialProfile.value, ht, ite_true, HeatSpatialSmoothing.average,
    BoundedRestartField.heatInitial, sub_zero]

namespace White

variable (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (hr : r < 1) (hC : 0 ≤ C)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (β : ℝ) (f : X → ℝ)

local notation "Sol" => WhiteMildCompetitor.Solution μ p heat.measurable D basis f β
set_option quotPrecheck false in
local notation "BoundedAt" => fun (b : ℝ≥0) (u : Sol) ↦
  ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ b → ∀ x, ∫ ω, u.value ((t, x), ω) ^ 2 ∂P ≤ M

private def fromMild (b : ℝ≥0) (u : Sol) (hb : BoundedAt b u) :=
  window P D.filtration b u.value u.measurable
    (fun t x ↦ (u.adapted x t).aestronglyMeasurable)
    (WhiteMildCompetitor.memLp_value μ p heat.measurable D basis f β u) hb

private theorem solves (b : ℝ≥0) (u : Sol) (hb : BoundedAt b u) :
    WhiteBoundedRestart.Solves μ p D basis β 0 b (fromMild μ p heat D basis β f b u hb)
      (fun q ↦ f q.1) := by
  intro T hT x
  let e : WhiteScalarTerms.Term μ D := ⟨T, WhiteMildCompetitor.integrand p u.value T x,
    u.membership T x, WhiteMildCompetitor.measurable_integrand μ p heat.measurable D u.toField T x,
    WhiteMildCompetitor.adapted_integrand μ p D u.toField T x⟩
  refine ⟨e, rfl, integrand_window p u.value T x, ?_⟩
  have he := u.mild T x
  filter_upwards [he] with ω hω
  change positiveField u.value (((T : ℝ), ω), x) =
    BoundedRestartField.heatInitial μ p (fun q ↦ f q.1) 0 T x ω +
      β * WhiteScalarTerms.value basis e ω
  rw [positiveField, ite_eq_left hT.1, Real.toNNReal_coe, ← heatInitial_zero_start μ p f T hT.1 x ω]
  exact hω

include hu hr hC in
/-- The source weighted contraction gives uniqueness for actual white mild fields on each bounded window. -/
theorem unique (b : ℝ≥0) (u v : Sol) (hu' : BoundedAt b u) (hv' : BoundedAt b v)
    (t : ℝ≥0) (ht : 0 < t) (htb : t ≤ b) (x : X) :
    (fun ω ↦ u.value ((t, x), ω)) =ᵐ[P] fun ω ↦ v.value ((t, x), ω) := by
  have h := WhiteBoundedRestart.unique μ p heat r C hu hr hC D basis β 0 b le_rfl
    (fromMild μ p heat D basis β f b u hu') (fromMild μ p heat D basis β f b v hv') (fun q ↦ f q.1)
    (solves μ p heat D basis β f b u hu') (solves μ p heat D basis β f b v hv')
    t ⟨NNReal.coe_pos.mpr ht, NNReal.coe_le_coe.mpr htb⟩ x
  change (fun ω ↦ positiveField u.value (((t : ℝ), ω), x)) =ᵐ[P]
    (fun ω ↦ positiveField v.value (((t : ℝ), ω), x)) at h
  simpa only [positiveField, ite_eq_left (NNReal.coe_pos.mpr ht), Real.toNNReal_coe] using h

end White

namespace Colored

variable (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hD : 0 < 1 + 2 * γ-r) (hC : 0 ≤ C)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
  (β : ℝ) (f : X → ℝ)

local notation "Sol" => ColoredMildCompetitor.Solution μ p heat.measurable γ D basis f β
set_option quotPrecheck false in
local notation "BoundedAt" => fun (b : ℝ≥0) (u : Sol) ↦
  ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ b → ∀ x, ∫ ω, u.value ((t, x), ω) ^ 2 ∂P ≤ M

private def fromMild (b : ℝ≥0) (u : Sol) (hb : BoundedAt b u) :=
  window P D.filtration b u.value u.measurable_value
    (fun t x ↦ (u.adapted_value x t).aestronglyMeasurable)
    (ColoredMildCompetitor.memLp_value μ p heat.measurable γ D basis f β u) hb

private theorem solves (b : ℝ≥0) (u : Sol) (hb : BoundedAt b u) :
    ColoredBoundedRestart.Solves μ p heat γ D basis β 0 b
      (fromMild μ p heat γ D basis β f b u hb) (fun q ↦ f q.1) := by
  intro T hT x
  let e := ColoredMildCompetitor.term μ p heat.measurable γ D u.toField T x
  refine ⟨e, rfl, integrand_window p u.value T x, ?_⟩
  have he := u.mild T x
  filter_upwards [he] with ω hω
  change positiveField u.value (((T : ℝ), ω), x) =
    BoundedRestartField.heatInitial μ p (fun q ↦ f q.1) 0 T x ω +
      β * ColoredScalarTerms.value basis e ω
  rw [positiveField, ite_eq_left hT.1, Real.toNNReal_coe, ← heatInitial_zero_start μ p f T hT.1 x ω]
  exact hω

include hu hγ hγr hD hC in
/-- The source weighted contraction gives uniqueness for actual colored mild fields on each bounded window. -/
theorem unique (b : ℝ≥0) (u v : Sol) (hu' : BoundedAt b u) (hv' : BoundedAt b v)
    (t : ℝ≥0) (ht : 0 < t) (htb : t ≤ b) (x : X) :
    (fun ω ↦ u.value ((t, x), ω)) =ᵐ[P] fun ω ↦ v.value ((t, x), ω) := by
  have h := ColoredBoundedRestart.unique μ p heat r C hu γ hγ hγr hD hC D basis β 0 b le_rfl
    (fromMild μ p heat γ D basis β f b u hu') (fromMild μ p heat γ D basis β f b v hv') (fun q ↦ f q.1)
    (solves μ p heat γ D basis β f b u hu') (solves μ p heat γ D basis β f b v hv')
    t ⟨NNReal.coe_pos.mpr ht, NNReal.coe_le_coe.mpr htb⟩ x
  change (fun ω ↦ positiveField u.value (((t : ℝ), ω), x)) =ᵐ[P]
    (fun ω ↦ positiveField v.value (((t : ℝ), ω), x)) at h
  simpa only [positiveField, ite_eq_left (NNReal.coe_pos.mpr ht), Real.toNNReal_coe] using h

end Colored
end BCCK.AmendedWeightedUniqueness
