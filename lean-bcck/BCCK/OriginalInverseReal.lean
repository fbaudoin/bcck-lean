module

public import BCCK.OriginalInverseLimit

/-! # Exact original real/complex Gamma compatibility

The common actual complex spectral inverse preserves the original real inclusion
under the source time-integrability condition, with the literal real heat integral.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.OriginalInverseReal
open HeatResolventComplexification HeatResolventRangeCalculus

/-- The literal original real L² inclusion is exactly norm preserving. -/
theorem norm_ofReal {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℝ 2 μ) :
    ‖ofReal μ f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [map_zero, smul_zero, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
    norm_sq_pair μ f 0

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
local notation "H" => Lp ℂ 2 μ
local notation "R" => HeatResolventComplexification.operator μ p hp hn hmass hsym r C hu hc
local notation "L" => calculus μ p hp hn hmass hsym r C hu hc hCK

local notation "ν" => ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK

local notation "J" => ResolventCyclicCalculus.action μ p hp hn hmass hsym r C hu hc hCK



/-- Literal real weighted original heat, in the original spatial measure. -/
def weightedHeat (γ : ℝ) (f : Lp ℝ 2 μ) (t : ℝ) : Lp ℝ 2 μ :=
  t ^ (γ - 1) • HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f

/-- Every actual real weighted heat vector is included as the actual complex weighted vector. -/
theorem ofReal_weightedHeat (γ : ℝ) (f : Lp ℝ 2 μ) (t : ℝ) :
    ofReal μ (weightedHeat μ p hp hn hmass hsym r C hu γ f t) =
      OriginalSpectralGamma.weightedHeat μ p hp hn hmass hsym r C hu γ (ofReal μ f) t := by
  rw [weightedHeat, map_smul, OriginalSpectralGamma.weightedHeat,
    HeatComplexEvolution.evolution_ofReal]

include hc in
/-- The actual real weighted Bochner vector is integrable under the source scalar norm condition. -/
theorem weightedHeat_integrable (γ : ℝ) (f : Lp ℝ 2 μ)
    (hf : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
      ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f‖) (Ioi 0)) :
    IntegrableOn (weightedHeat μ p hp hn hmass hsym r C hu γ f) (Ioi 0) := by
  have hm : AEStronglyMeasurable (weightedHeat μ p hp hn hmass hsym r C hu γ f)
      (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const (γ - 1)).aestronglyMeasurable.smul (HeatLaplaceResolvent.continuous_orbit
      μ p hp hn hmass hsym r C hu hc f).aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  apply hf.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [weightedHeat, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _)]

/-- The common spectral inverse on original real inputs is the inclusion of the literal real Gamma integral. -/
theorem bochner_gamma (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (f : Lp ℝ 2 μ)
    (hf : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
      ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f‖) (Ioi 0)) :
    ∃ hd : ofReal μ f ∈ SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ ⟨ofReal μ f, hd⟩ =
        ofReal μ ((Real.Gamma γ)⁻¹ • ∫ t in Ioi (0 : ℝ),
          weightedHeat μ p hp hn hmass hsym r C hu γ f t) := by
  have hcomplex : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
      ‖HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t (ofReal μ f)‖) (Ioi 0) := by
    simpa only [HeatComplexEvolution.evolution_ofReal, norm_ofReal] using hf
  obtain ⟨hd, heq⟩ := OriginalInverseLimit.bochner_gamma
    μ p hp hn hmass hsym r C hu hc hCK hr γ hγ (ofReal μ f) hcomplex
  refine ⟨hd, ?_⟩
  rw [heq, map_smul]
  congr 1
  rw [← (ofReal μ).integral_comp_comm
    (weightedHeat_integrable μ p hp hn hmass hsym r C hu hc γ f hf)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t ↦
    (ofReal_weightedHeat μ p hp hn hmass hsym r C hu γ f t).symm)

end BCCK.OriginalInverseReal
