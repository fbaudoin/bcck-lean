module

public import BCCK.ResolventCyclicCalculus
public import BCCK.SpectralInverseMultiplication

/-! # Actual original heat in its constructed cyclic spectral calculus

The scalar multiplication model is now connected to the original heat through
an actually constructed cyclic isometry, rather than assumed as a representation.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.OriginalSpectralGamma
open HeatResolventRangeCalculus GeneratorScalarMeasure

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

/-- The actual scalar constant-one vector in each original-vector spectral measure. -/
def one (u : H) : Lp ℝ 2 (ν u) := ContinuousMap.toLp 2 (ν u) ℝ 1

/-- Exact scalar model heat on the constant vector, with the null resolvent endpoint respected. -/
theorem modelHeat_eq_toLp (u : H) (t : ℝ) (ht : 0 < t) :
    UnboundedSpectralHeat.heat (ν u) parameter measurable_parameter parameter_nonneg
      t.toNNReal (one μ p hp hn hmass hsym r C hu hc hCK u) =
        ContinuousMap.toLp 2 (ν u) ℝ (phi t) := by
  rw [UnboundedSpectralHeat.heat_apply]
  apply Lp.ext
  filter_upwards [UnboundedSpectralHeat.coeFn_evolve (ν u) parameter measurable_parameter
    parameter_nonneg t.toNNReal (one μ p hp hn hmass hsym r C hu hc hCK u),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u) (1 : C(Coordinate, ℝ)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u) (phi t),
    ae_resolvent_ne_zero μ p hp hn hmass hsym r C hu hc hCK u] with ρ hh h1 hphi hρ
  rw [hh, hphi]
  change UnboundedSpectralHeat.weight parameter t.toNNReal ρ *
    (one μ p hp hn hmass hsym r C hu hc hCK u) ρ = phi t ρ
  rw [show (one μ p hp hn hmass hsym r C hu hc hCK u) ρ = 1 from h1, mul_one,
    UnboundedSpectralHeat.weight, Real.coe_toNNReal t ht.le, parameter, ite_eq_right hρ,
    phi_apply_pos t ht ρ (lt_of_le_of_ne ρ.property.1 (Ne.symm hρ))]
  congr 1
  ring

/-- The constructed cyclic model maps to the actual original heat, not to a supplied operator. -/
theorem action_modelHeat (u : H) (t : ℝ) (ht : 0 < t) :
    J u (UnboundedSpectralHeat.heat (ν u) parameter measurable_parameter parameter_nonneg
      t.toNNReal (one μ p hp hn hmass hsym r C hu hc hCK u)) =
        HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u := by
  rw [modelHeat_eq_toLp μ p hp hn hmass hsym r C hu hc hCK u t ht,
    ResolventCyclicCalculus.action_toLp,
    HeatResolventReconstruction.evolution_eq_candidate
      μ p hp hn hmass hsym r C hu hc hCK t ht.le]
  rfl

/-- The literal original weighted heat vector in the source Gamma formula. -/
def weightedHeat (γ : ℝ) (u : H) (t : ℝ) : H :=
  t ^ (γ - 1) • HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u

/-- The proved cyclic isometry identifies the actual positive-time weighted vectors. -/
theorem action_weightedHeat (γ : ℝ) (u : H) (t : ℝ) (ht : 0 < t) :
    J u (SpectralInverseMultiplication.weightedHeat (ν u) γ parameter measurable_parameter
      parameter_nonneg (one μ p hp hn hmass hsym r C hu hc hCK u) t) =
        weightedHeat μ p hp hn hmass hsym r C hu γ u t := by
  rw [SpectralInverseMultiplication.weightedHeat, map_smul, action_modelHeat
    μ p hp hn hmass hsym r C hu hc hCK u t ht]
  rfl

/-- Actual original Bochner integrability implies scalar cyclic Bochner integrability. -/
theorem model_weightedHeat_integrable (γ : ℝ) (u : H)
    (hf : IntegrableOn (weightedHeat μ p hp hn hmass hsym r C hu γ u) (Ioi 0)) :
    IntegrableOn (SpectralInverseMultiplication.weightedHeat (ν u) γ parameter
      measurable_parameter parameter_nonneg (one μ p hp hn hmass hsym r C hu hc hCK u))
        (Ioi 0) := by
  apply (integrable_norm_iff (SpectralInverseMultiplication.weightedHeat_aestronglyMeasurable
    (ν u) γ parameter measurable_parameter parameter_nonneg
      (one μ p hp hn hmass hsym r C hu hc hCK u))).mp
  apply hf.norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← action_weightedHeat μ p hp hn hmass hsym r C hu hc hCK γ u t ht,
    LinearIsometry.norm_map]

/-- The actual inverse-energy definition is exactly the cyclic model's singular energy. -/
theorem energy_one (γ : ℝ) (u : H) :
    SpectralInverseMultiplication.energy (ν u) γ parameter
      (one μ p hp hn hmass hsym r C hu hc hCK u) =
        inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u := by
  rw [inverseEnergy, GeneratorScalarMeasure.measure,
    lintegral_map (f := fun a : ℝ ↦ ENNReal.ofReal a ^ (-2 * γ))
      ((measurable_id.ennreal_ofReal).pow_const _) measurable_parameter,
    SpectralInverseMultiplication.energy]
  apply lintegral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u)
    (1 : C(Coordinate, ℝ))] with ρ hρ
  rw [show (one μ p hp hn hmass hsym r C hu hc hCK u) ρ = 1 from hρ]
  simp only [one_pow, ENNReal.ofReal_one, mul_one]

/-- Actual time integrability derives finite original spectral inverse energy, not an assumed domain. -/
theorem inverseEnergy_lt_top (γ : ℝ) (hγ : 0 < γ) (u : H)
    (hf : IntegrableOn (weightedHeat μ p hp hn hmass hsym r C hu γ u) (Ioi 0)) :
    inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞ := by
  rw [← energy_one μ p hp hn hmass hsym r C hu hc hCK]
  exact SpectralInverseMultiplication.energy_lt_top_of_weightedHeat_integrable
    (ν u) γ hγ parameter measurable_parameter parameter_nonneg
    (one μ p hp hn hmass hsym r C hu hc hCK u)
    (model_weightedHeat_integrable μ p hp hn hmass hsym r C hu hc hCK γ u hf)

/-- Finite original spectral energy is exactly the cyclic singular inverse-domain condition. -/
theorem one_mem_domain_iff (γ : ℝ) (hγ : 0 < γ) (u : H) :
    one μ p hp hn hmass hsym r C hu hc hCK u ∈
      SpectralInverseMultiplication.domain (ν u) γ parameter ↔
        inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞ := by
  rw [SpectralInverseMultiplication.mem_domain_iff_energy (ν u) γ hγ parameter
    measurable_parameter parameter_nonneg, energy_one μ p hp hn hmass hsym r C hu hc hCK]

/-- The inverse power applied to `u`, constructed in the cyclic subspace of `u`, for `u` of finite
inverse energy. -/
def cyclicInverse (γ : ℝ) (hγ : 0 < γ) (u : H)
    (he : inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞) : H :=
  J u (SpectralInverseMultiplication.inverse (ν u) γ parameter
    ⟨one μ p hp hn hmass hsym r C hu hc hCK u,
      (one_mem_domain_iff μ p hp hn hmass hsym r C hu hc hCK γ hγ u).mpr he⟩)

/-- Its squared original-vector norm is exactly the genuine extended spectral energy. -/
theorem inverseEnergy_eq_norm_sq (γ : ℝ) (hγ : 0 < γ) (u : H)
    (he : inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞) :
    inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u =
      ENNReal.ofReal (‖cyclicInverse μ p hp hn hmass hsym r C hu hc hCK γ hγ u he‖ ^ 2) := by
  let f : SpectralInverseMultiplication.domain (ν u) γ parameter :=
    ⟨one μ p hp hn hmass hsym r C hu hc hCK u,
      (one_mem_domain_iff μ p hp hn hmass hsym r C hu hc hCK γ hγ u).mpr he⟩
  have hnorm : ‖cyclicInverse μ p hp hn hmass hsym r C hu hc hCK γ hγ u he‖ =
      ‖SpectralInverseMultiplication.inverse (ν u) γ parameter f‖ :=
    (J u).norm_map _
  rw [hnorm, ← SpectralInverseMultiplication.energy_eq_norm_sq_inverse
    (ν u) γ parameter parameter_nonneg f]
  exact (energy_one μ p hp hn hmass hsym r C hu hc hCK γ u).symm

/-- Gamma formula for the derived cyclic inverse candidate; no common inverse operator asserted. -/
theorem bochner_gamma (γ : ℝ) (hγ : 0 < γ) (u : H)
    (hf : IntegrableOn (weightedHeat μ p hp hn hmass hsym r C hu γ u) (Ioi 0)) :
    cyclicInverse μ p hp hn hmass hsym r C hu hc hCK γ hγ u
      (inverseEnergy_lt_top μ p hp hn hmass hsym r C hu hc hCK γ hγ u hf) =
        (Real.Gamma γ)⁻¹ • ∫ t in Ioi (0 : ℝ),
          weightedHeat μ p hp hn hmass hsym r C hu γ u t := by
  have hm := model_weightedHeat_integrable μ p hp hn hmass hsym r C hu hc hCK γ u hf
  obtain ⟨hd, heq⟩ := SpectralInverseMultiplication.bochner_gamma (ν u) γ hγ
    parameter measurable_parameter parameter_nonneg
    (one μ p hp hn hmass hsym r C hu hc hCK u) hm
  change J u (SpectralInverseMultiplication.inverse (ν u) γ parameter
    ⟨one μ p hp hn hmass hsym r C hu hc hCK u, hd⟩) = _
  rw [heq, map_smul]
  congr 1
  rw [← (J u).integral_comp_comm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact action_weightedHeat μ p hp hn hmass hsym r C hu hc hCK γ u t ht

end BCCK.OriginalSpectralGamma
