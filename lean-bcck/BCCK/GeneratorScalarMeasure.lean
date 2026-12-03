module

public import BCCK.ResolventOneAtom

/-! # Actual original heat scalar measures in the unbounded generator parameter

These measures are transported from the actual bounded resolvent and retain
exact heat moments. No common unitary spectral representation is postulated.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.GeneratorScalarMeasure
open HeatResolventRangeCalculus

/-- The true unbounded generator parameter; zero resolvent frequency has a measurable extension. -/
def parameter (ρ : Coordinate) : ℝ := if (ρ : ℝ) = 0 then 0 else (ρ : ℝ)⁻¹ - 1

/-- The actual change of spectral parameter is Borel measurable. -/
theorem measurable_parameter : Measurable parameter :=
  Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const (measurable_subtype_coe.inv.sub measurable_const)

/-- All actual generator parameters are nonnegative, without a uniform upper bound. -/
theorem parameter_nonneg (ρ : Coordinate) : 0 ≤ parameter ρ := by
  by_cases hz : (ρ : ℝ) = 0
  · simp only [parameter, ite_eq_left hz, le_refl]
  · simp only [parameter, ite_eq_right hz]
    exact sub_nonneg.mpr ((one_le_inv₀
      (lt_of_le_of_ne ρ.property.1 (Ne.symm hz))).mpr ρ.property.2)

/-- The only zero parameters are the two resolvent endpoints, each proved null separately. -/
theorem parameter_eq_zero_iff (ρ : Coordinate) :
    parameter ρ = 0 ↔ (ρ : ℝ) = 0 ∨ (ρ : ℝ) = 1 := by
  by_cases hz : (ρ : ℝ) = 0
  · simp [parameter, hz]
  · rw [parameter, ite_eq_right hz]
    simp only [hz, false_or]
    constructor
    · intro h
      have hi : (ρ : ℝ)⁻¹ = 1 := sub_eq_zero.mp h
      have he := congrArg Inv.inv hi
      simpa only [inv_inv, inv_one] using he
    · intro h
      simp only [h, inv_one, sub_self]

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

/-- Actual vector-dependent original-generator scalar measure on the real line. -/
def measure (u : H) : Measure ℝ := Measure.map parameter
  (ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK u)

instance measure_finite (u : H) : IsFiniteMeasure
    (measure μ p hp hn hmass hsym r C hu hc hCK u) := Measure.isFiniteMeasure_map _ _

/-- The original vector norm is preserved by the true change of spectral parameter. -/
theorem measure_univ (u : H) :
    measure μ p hp hn hmass hsym r C hu hc hCK u univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [measure, Measure.map_apply measurable_parameter MeasurableSet.univ, preimage_univ]
  exact ResolventSpectralMeasure.measure_univ μ p hp hn hmass hsym r C hu hc hCK u

/-- The actual generator scalar measure has no zero atom; both exceptional endpoints are null. -/
theorem measure_zero (hr : 0 < r) (u : H) :
    measure μ p hp hn hmass hsym r C hu hc hCK u {0} = 0 := by
  rw [measure, Measure.map_apply measurable_parameter (measurableSet_singleton 0)]
  have he : parameter ⁻¹' {0} = {ρ : Coordinate | (ρ : ℝ) = 0} ∪
      {ρ : Coordinate | (ρ : ℝ) = 1} := by
    ext ρ
    exact parameter_eq_zero_iff ρ
  rw [he]
  exact measure_union_null
    (ResolventZeroAtom.measure_zero μ p hp hn hmass hsym r C hu hc hCK u)
    (ResolventOneAtom.measure_one μ p hp hn hmass hsym r C hu hc hCK hr u)

/-- The original generator scalar measures are genuinely supported on nonnegative parameters. -/
theorem ae_parameter_nonneg (u : H) :
    ∀ᵐ a ∂measure μ p hp hn hmass hsym r C hu hc hCK u, 0 ≤ a := by
  exact (ae_map_iff measurable_parameter.aemeasurable
    (show MeasurableSet {a : ℝ | 0 ≤ a} from measurableSet_Ici)).mpr
      (Filter.Eventually.of_forall parameter_nonneg)

/-- Away from the proved null zero-resolvent endpoint, the exact heat parameter is unchanged. -/
theorem ae_resolvent_ne_zero (u : H) :
    ∀ᵐ (ρ : Coordinate) ∂ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK u,
      (ρ : ℝ) ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using
    ResolventZeroAtom.measure_zero μ p hp hn hmass hsym r C hu hc hCK u

/-- Exact heat norm moments for the actual original operator in the unbounded parameter. -/
theorem norm_evolution_sq (t : ℝ) (ht : 0 < t) (u : H) :
    ‖HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u‖ ^ 2 =
      ∫ a, (Real.exp (-t * a)) ^ 2
        ∂measure μ p hp hn hmass hsym r C hu hc hCK u := by
  rw [measure, integral_map (f := fun a : ℝ ↦ (Real.exp (-t * a)) ^ 2)
    measurable_parameter.aemeasurable
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable,
    HeatResolventReconstruction.evolution_eq_candidate
      μ p hp hn hmass hsym r C hu hc hCK t ht.le]
  change ‖L (phi t) u‖ ^ 2 = _
  rw [ResolventSpectralMeasure.norm_calculus_apply_sq μ p hp hn hmass hsym r C hu hc hCK]
  apply integral_congr_ae
  filter_upwards [ae_resolvent_ne_zero μ p hp hn hmass hsym r C hu hc hCK u] with ρ hρ
  rw [parameter, ite_eq_right hρ,
    phi_apply_pos t ht ρ (lt_of_le_of_ne ρ.property.1 (Ne.symm hρ))]

/-- Exact quadratic heat moments of the actual original complex operator. -/
theorem integral_heat (t : ℝ) (ht : 0 < t) (u : H) :
    (∫ a, Real.exp (-t * a) ∂measure μ p hp hn hmass hsym r C hu hc hCK u) =
      (inner ℂ u (HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u)).re := by
  rw [measure, integral_map (f := fun a : ℝ ↦ Real.exp (-t * a))
    measurable_parameter.aemeasurable
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
    HeatResolventReconstruction.evolution_eq_candidate
      μ p hp hn hmass hsym r C hu hc hCK t ht.le]
  have he := ResolventSpectralMeasure.integral_continuous
    μ p hp hn hmass hsym r C hu hc hCK u (phi t)
  change (∫ ρ, Real.exp (-t * parameter ρ)
    ∂ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK u) =
      (inner ℂ u (L (phi t) u)).re
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_resolvent_ne_zero μ p hp hn hmass hsym r C hu hc hCK u] with ρ hρ
  rw [parameter, ite_eq_right hρ,
    phi_apply_pos t ht ρ (lt_of_le_of_ne ρ.property.1 (Ne.symm hρ))]

/-- Original inverse energy retains the genuinely infinite zero-frequency weight. -/
def inverseEnergy (γ : ℝ) (u : H) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal a ^ (-2 * γ) ∂measure μ p hp hn hmass hsym r C hu hc hCK u

end BCCK.GeneratorScalarMeasure
