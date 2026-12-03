module

public import BCCK.GeneratorBorelProjectionBoolean
public import BCCK.OriginalInverseLimit

/-! # Spectral integration for the original generator projections -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace BCCK.GeneratorBorelSpectralIntegral
open GeneratorScalarMeasure HeatResolventRangeCalculus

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
local notation "ν" => ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK
local notation "J" => ResolventCyclicCalculus.action μ p hp hn hmass hsym r C hu hc hCK


local notation "η" => GeneratorScalarMeasure.measure μ p hp hn hmass hsym r C hu hc hCK
local notation "E" => GeneratorBorelProjection.operator μ p hp hn hmass hsym r C hu hc hCK
local notation "D" => SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK
local notation "I" => SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK
local notation "q" => parameter

theorem measurePreserving_parameter (u : H) : MeasurePreserving q (ν u) (η u) :=
  ⟨measurable_parameter, rfl⟩

def pullback (u : H) : Lp ℝ 2 (η u) →ₗᵢ[ℝ] Lp ℝ 2 (ν u) :=
  Lp.compMeasurePreservingₗᵢ ℝ q (measurePreserving_parameter
    μ p hp hn hmass hsym r C hu hc hCK u)

local notation "K" => pullback μ p hp hn hmass hsym r C hu hc hCK

private theorem pullback_ae (u : H) (v : Lp ℝ 2 (η u)) :
    (K u v : Coordinate → ℝ) =ᵐ[ν u] (v : ℝ → ℝ) ∘ q :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_parameter μ p hp hn hmass hsym r C hu hc hCK u)

private theorem pullback_toLp_ae (u : H) {m : ℝ → ℝ} (hm : MemLp m 2 (η u)) :
    (K u (hm.toLp m) : Coordinate → ℝ) =ᵐ[ν u] m ∘ q :=
  (pullback_ae μ p hp hn hmass hsym r C hu hc hCK u _).trans
    (ae_of_ae_map measurable_parameter.aemeasurable (MemLp.coeFn_toLp hm))

/-- Spectral integration on the original vector from its real scalar (L^2) space. -/
def integrate (u : H) : Lp ℝ 2 (η u) →ₗᵢ[ℝ] H := (J u).comp (K u)

private theorem pullback_indicator (A : Set ℝ) (hA : MeasurableSet A) (u : H) :
    K u (indicatorConstLp 2 hA (measure_ne_top (η u) A) (1 : ℝ)) =
      GeneratorBorelProjection.indicatorClass (ν u) (q ⁻¹' A) (measurable_parameter hA) := by
  apply Lp.ext
  have hA' : (indicatorConstLp 2 hA (measure_ne_top (η u) A) (1 : ℝ) : ℝ → ℝ)
      =ᵐ[η u] A.indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  have hB : (GeneratorBorelProjection.indicatorClass (ν u) (q ⁻¹' A)
      (measurable_parameter hA) : Coordinate → ℝ) =ᵐ[ν u]
      (q ⁻¹' A).indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  filter_upwards [pullback_ae μ p hp hn hmass hsym r C hu hc hCK u _,
    ae_of_ae_map measurable_parameter.aemeasurable hA', hB] with ρ h₁ h₂ h₃
  rw [h₁, Function.comp_apply, h₂, h₃]
  by_cases hm : q ρ ∈ A <;> simp [hm]

/-- The integral of a Borel indicator is the action of the common Borel projection. -/
theorem integrate_indicator (A : Set ℝ) (hA : MeasurableSet A) (u : H) :
    integrate μ p hp hn hmass hsym r C hu hc hCK u
      (indicatorConstLp 2 hA (measure_ne_top (η u) A) 1) = E A hA u := by
  change J u (K u _) = J u (GeneratorBorelProjection.indicatorClass (ν u) _ _)
  rw [pullback_indicator]

/-- The scalar measure is the real diagonal of the projection measure. -/
theorem measure_real_apply (A : Set ℝ) (hA : MeasurableSet A) (u : H) :
    (η u).real A = (inner ℂ (E A hA u) u).re := by
  rw [GeneratorBorelProjection.operator, GeneratorBorelProjection.coordinateOperator_re_inner,
    Measure.real, Measure.real, GeneratorScalarMeasure.measure,
    Measure.map_apply measurable_parameter hA]

/-- The indicator identity determines the spectral integral by (L^2) continuity. -/
theorem integrate_unique (u : H) (T : Lp ℝ 2 (η u) →L[ℝ] H)
    (hT : ∀ (A : Set ℝ) (hA : MeasurableSet A),
      T (indicatorConstLp 2 hA (measure_ne_top (η u) A) 1) = E A hA u) :
    T = (integrate μ p hp hn hmass hsym r C hu hc hCK u).toContinuousLinearMap := by
  ext v : 1
  let S := (integrate μ p hp hn hmass hsym r C hu hc hCK u).toContinuousLinearMap
  change T v = S v
  refine Lp.induction (by norm_num) (fun x ↦ T x = S x) ?_ ?_ ?_ v
  · intro c A hA hμA
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hc' : indicatorConstLp 2 hA hμA.ne c =
        c • indicatorConstLp 2 hA hμA.ne (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (c := c) (p := 2) (hs := hA) (hμs := hμA.ne),
        indicatorConstLp_coeFn (c := (1 : ℝ)) (p := 2) (hs := hA) (hμs := hμA.ne),
        Lp.coeFn_smul c (indicatorConstLp 2 hA hμA.ne (1 : ℝ))] with a h₁ h₂ h₃
      simp only [h₁, h₃, Pi.smul_apply, h₂]
      by_cases ha : a ∈ A <;> simp [ha]
    rw [hc', map_smul, map_smul, hT A hA]
    exact congrArg (c • ·)
      (integrate_indicator μ p hp hn hmass hsym r C hu hc hCK A hA u).symm
  · intro f g hf hg _ hfa hga
    rw [map_add, map_add, hfa, hga]
  · exact isClosed_eq T.continuous S.continuous

/-- Order zero is defined on the whole original (L^2) space by the identity. -/
def zeroOrder : H →L[ℂ] H := ContinuousLinearMap.id ℂ H

/-- The constant spectral multiplier gives the original order-zero operator. -/
theorem integrate_one (u : H) :
    integrate μ p hp hn hmass hsym r C hu hc hCK u
      (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (η u) Set.univ) 1) =
      zeroOrder μ u := by
  rw [integrate_indicator, GeneratorBorelProjection.operator_univ]
  rfl

/-- The scalar diagonal of the common projection has full measure on `(0, ∞)`. -/
theorem restrict_Ioi (hr : 0 < r) (u : H) : (η u).restrict (Ioi 0) = η u := by
  apply Measure.restrict_eq_self_of_ae_mem
  have hz : ∀ᵐ a ∂η u, a ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_zero μ p hp hn hmass hsym r C hu hc hCK hr u
  filter_upwards [ae_parameter_nonneg μ p hp hn hmass hsym r C hu hc hCK u, hz] with a ha hne
  exact lt_of_le_of_ne ha hne.symm

/-- The actual heat operator is the integral of the exponential against the common projections. -/
theorem heat_integral (t : ℝ) (ht : 0 < t) (u : H) :
    ∃ hm : MemLp (fun a : ℝ ↦ Real.exp (-t * a)) 2 (η u),
      integrate μ p hp hn hmass hsym r C hu hc hCK u (hm.toLp _) =
        HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u := by
  have hm : MemLp (fun a : ℝ ↦ Real.exp (-t * a)) 2 (η u) := by
    refine MemLp.of_bound (by fun_prop) 1 ?_
    filter_upwards [ae_parameter_nonneg μ p hp hn hmass hsym r C hu hc hCK u] with a ha
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) ha)
  have he : K u (hm.toLp _) = ContinuousMap.toLp 2 (ν u) ℝ (phi t) := by
    apply Lp.ext
    filter_upwards [pullback_toLp_ae μ p hp hn hmass hsym r C hu hc hCK u hm,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u) (phi t),
      ae_resolvent_ne_zero μ p hp hn hmass hsym r C hu hc hCK u] with ρ h₁ h₂ h₃
    rw [h₁, h₂, Function.comp_apply, phi_apply_pos t ht ρ
      (lt_of_le_of_ne ρ.property.1 h₃.symm), parameter, ite_eq_right h₃]
  refine ⟨hm, ?_⟩
  change J u (K u _) = _
  rw [he, ResolventCyclicCalculus.action_toLp,
    HeatResolventReconstruction.evolution_eq_candidate μ p hp hn hmass hsym r C hu hc hCK t ht.le]
  rfl

private theorem inverseValue_one_ae (γ : ℝ) (u : H) :
    SpectralInverseMultiplication.inverseValue γ q
      (OriginalSpectralGamma.one μ p hp hn hmass hsym r C hu hc hCK u)
        =ᵐ[ν u] (fun ρ ↦ (q ρ) ^ (-γ)) := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u)
    (1 : C(Coordinate, ℝ))] with ρ hρ
  change OriginalSpectralGamma.one μ p hp hn hmass hsym r C hu hc hCK u ρ = 1 at hρ
  rw [SpectralInverseMultiplication.inverseValue, hρ, mul_one]

private theorem inverseEnergy_iff_memLp (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H) :
    inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞ ↔
      MemLp (fun a : ℝ ↦ a ^ (-γ)) 2 (η u) := by
  have hm : Measurable (fun a : ℝ ↦ a ^ (-γ)) := measurable_id.pow_const _
  rw [← OriginalSpectralGamma.one_mem_domain_iff μ p hp hn hmass hsym r C hu hc hCK γ hγ u,
    GeneratorScalarMeasure.measure, memLp_map_measure_iff hm.aestronglyMeasurable measurable_parameter.aemeasurable]
  change (_ ∧ MemLp (SpectralInverseMultiplication.inverseValue γ q
    (OriginalSpectralGamma.one μ p hp hn hmass hsym r C hu hc hCK u)) 2 (ν u)) ↔ _
  rw [memLp_congr_ae (inverseValue_one_ae μ p hp hn hmass hsym r C hu hc hCK γ u)]
  refine and_iff_right ?_
  have hz : ∀ᵐ ρ ∂ν u, q ρ ≠ 0 := by
    have hz' : ∀ᵐ a ∂η u, a ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_zero μ p hp hn hmass hsym r C hu hc hCK hr u
    exact ae_of_ae_map measurable_parameter.aemeasurable hz'
  filter_upwards [hz] with ρ hρ h
  exact (hρ h).elim

/-- The common inverse domain is exactly square-integrability of the positive-order multiplier. -/
theorem mem_domain_iff_memLp (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H) :
    u ∈ D γ hγ ↔ MemLp (fun a : ℝ ↦ a ^ (-γ)) 2 (η u) :=
  (OriginalInverseLimit.mem_domain_iff_inverseEnergy_lt_top
    μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u).trans
    (inverseEnergy_iff_memLp μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u)

/-- The exact extended energy test with the positive spectral integration range. -/
theorem mem_domain_iff_positive_energy_lt_top (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H) :
    u ∈ D γ hγ ↔ (∫⁻ a in Ioi 0, ENNReal.ofReal a ^ (-2 * γ) ∂η u) < ∞ := by
  rw [restrict_Ioi μ p hp hn hmass hsym r C hu hc hCK hr u]
  exact OriginalInverseLimit.mem_domain_iff_inverseEnergy_lt_top
    μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u

/-- The common inverse is the spectral integral of the inverse power on its exact domain. -/
theorem inverse_eq_integrate (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H)
    (hm : MemLp (fun a : ℝ ↦ a ^ (-γ)) 2 (η u)) :
    I γ hγ ⟨u, (mem_domain_iff_memLp μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u).mpr hm⟩ =
      integrate μ p hp hn hmass hsym r C hu hc hCK u (hm.toLp _) := by
  have he := (inverseEnergy_iff_memLp μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u).mpr hm
  rw [OriginalInverseLimit.inverse_eq_cyclicInverse μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u he]
  unfold OriginalSpectralGamma.cyclicInverse integrate
  apply congrArg (J u)
  apply Lp.ext
  exact (SpectralInverseMultiplication.coeFn_inverse (ν u) γ q _).trans
    ((inverseValue_one_ae μ p hp hn hmass hsym r C hu hc hCK γ u).trans
      (pullback_toLp_ae μ p hp hn hmass hsym r C hu hc hCK u hm).symm)

end BCCK.GeneratorBorelSpectralIntegral
