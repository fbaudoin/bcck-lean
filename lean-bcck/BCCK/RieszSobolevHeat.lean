module
public import BCCK.RieszHeatAdmissible
public import BCCK.HeatL2C0
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # Genuine heat contraction on the existing covariance-null Sobolev completion

The completed actual Riesz realization has closed original-L² range. Dense
original tests and their proved signed heat intertwining show that actual heat
preserves this range. Its isometric range inverse therefore constructs heat
on the same quotient/completion, with no raw pointwise linearity assumption.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.RieszSobolevHeat
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z => p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

local notation "J" => RieszSobolev.realization μ γ p hp
local notation "T" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu

include hp hn hmass hsym hCK hu
/-- Dense full-class heat intertwining and the closed completed image prove actual range invariance. -/
theorem range_invariant (t : ℝ) : Set.MapsTo (T t) (Set.range J) (Set.range J) := by
  have hclosed : IsClosed (Set.range J) := (J).isometry.isClosedEmbedding.isClosed_range
  have hc : IsClosed {u : Lp ℝ 2 μ | T t u ∈ Set.range J} := hclosed.preimage (T t).continuous
  have htest : Set.range (RieszSobolev.transform μ γ p hp) ⊆
      {u : Lp ℝ 2 μ | T t u ∈ Set.range J} := by
    rintro _ ⟨f, rfl⟩
    change T t (RieszSobolev.transform μ γ p hp f) ∈ Set.range J
    by_cases ht : 0 < t
    · rw [HeatL2Decay.evolution_of_pos μ p hp hn hmass hsym r C hu ht,
        ← RieszHeatAdmissible.transform_heatTest μ p hp hn hmass hsym hCK r C hu γ t ht f]
      exact ⟨RieszSobolev.embed μ γ p hp
        (RieszHeatAdmissible.heatTest μ p hp hn hmass hsym hCK r C hu γ t ht f),
        RieszSobolev.realization_embed μ γ p hp _⟩
    · simp only [HeatL2Decay.evolution, dite_eq_right ht, ContinuousLinearMap.id_apply]
      exact ⟨RieszSobolev.embed μ γ p hp f, RieszSobolev.realization_embed μ γ p hp f⟩
  intro u hu'
  exact closure_minimal htest hc ((RieszSobolev.range_realization μ γ p hp) ▸ hu')

/-- Restriction of actual original-L² heat to the genuinely invariant completed realization range. -/
def rangeOperator (t : ℝ) : (J).toLinearMap.range →L[ℝ] (J).toLinearMap.range :=
  ((T t).comp (J).toLinearMap.range.subtypeL).codRestrict (J).toLinearMap.range
    (fun u => range_invariant μ γ p hp hn hmass hsym hCK r C hu t u.property)

/-- Heat on the same covariance-null Hilbert completion, constructed through its actual isometric range. -/
def operator (t : ℝ) : RieszSobolev.Sobolev μ γ p hp →L[ℝ] RieszSobolev.Sobolev μ γ p hp :=
  (J).equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((rangeOperator μ γ p hp hn hmass hsym hCK r C hu t).comp
      (J).equivRange.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The completed actual Riesz realization intertwines the constructed Sobolev heat with actual L² heat. -/
theorem realization_operator (t : ℝ) (u : RieszSobolev.Sobolev μ γ p hp) :
    J (operator μ γ p hp hn hmass hsym hCK r C hu t u) = T t (J u) := by
  have hh := congrArg (fun v : (J).toLinearMap.range => (v : Lp ℝ 2 μ))
    ((J).equivRange.apply_symm_apply ((rangeOperator μ γ p hp hn hmass hsym hCK r C hu t) ((J).equivRange u)))
  exact hh

/-- The constructed completion operator agrees with the actual heat integral on every embedded test. -/
theorem operator_embed (t : ℝ) (ht : 0 < t) (f : RieszSobolev.TestSpace μ γ p hp) :
    operator μ γ p hp hn hmass hsym hCK r C hu t (RieszSobolev.embed μ γ p hp f) =
      RieszSobolev.embed μ γ p hp (RieszHeatAdmissible.heatTest μ p hp hn hmass hsym hCK r C hu γ t ht f) := by
  apply (J).injective
  rw [realization_operator, RieszSobolev.realization_embed, RieszSobolev.realization_embed,
    RieszHeatAdmissible.transform_heatTest, HeatL2Decay.evolution_of_pos μ p hp hn hmass hsym r C hu ht]

/-- Actual original-L² contraction transports through the genuine isometric completed realization. -/
theorem norm_operator_apply_le (t : ℝ) (u : RieszSobolev.Sobolev μ γ p hp) :
    ‖operator μ γ p hp hn hmass hsym hCK r C hu t u‖ ≤ ‖u‖ := by
  rw [← (J).norm_map (operator μ γ p hp hn hmass hsym hCK r C hu t u), realization_operator,
    ← (J).norm_map u]
  exact HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu t (J u)

/-- The actual completed heat operators have norm at most one, without a covariance bound. -/
theorem norm_operator_le (t : ℝ) : ‖operator μ γ p hp hn hmass hsym hCK r C hu t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using norm_operator_apply_le μ γ p hp hn hmass hsym hCK r C hu t u

/-- Time zero is the identity on this same covariance-null completion. -/
@[simp] theorem operator_zero : operator μ γ p hp hn hmass hsym hCK r C hu 0 =
    ContinuousLinearMap.id ℝ (RieszSobolev.Sobolev μ γ p hp) := by
  apply ContinuousLinearMap.ext
  intro u
  apply (J).injective
  rw [realization_operator, HeatL2Decay.evolution_zero, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

/-- Literal CK yields the exact semigroup law on the actual completed Sobolev space. -/
theorem operator_comp (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (operator μ γ p hp hn hmass hsym hCK r C hu s).comp
      (operator μ γ p hp hn hmass hsym hCK r C hu t) =
        operator μ γ p hp hn hmass hsym hCK r C hu (s + t) := by
  apply ContinuousLinearMap.ext
  intro u
  apply (J).injective
  simp only [ContinuousLinearMap.comp_apply]
  rw [realization_operator, realization_operator, realization_operator]
  exact congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L (J u))
    (HeatL2Decay.evolution_comp μ p hp hn hmass hsym r C hu hCK s t hs ht)

/-- Genuine original-L² orbit continuity transports to this existing Sobolev completion. -/
theorem continuous_orbit
    (hc : ∀ v : Lp ℝ 2 μ, Continuous (fun t : ℝ≥0 => T t v))
    (u : RieszSobolev.Sobolev μ γ p hp) :
    Continuous (fun t : ℝ≥0 => operator μ γ p hp hn hmass hsym hCK r C hu t u) := by
  apply (J).isometry.isEmbedding.continuous_iff.mpr
  simpa only [Function.comp_def, realization_operator] using hc (J u)

end BCCK.RieszSobolevHeat

namespace BCCK.RieszSobolevHeat

/-- Original source geometry and actual heat estimates discharge Sobolev heat C0 on the completed space. -/
theorem continuous_orbit_of_ahlfors {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] (μ : Measure X) (γ : ℝ) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
    (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (hsym : ∀ t x y, p t x y = p t y x)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z => p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (o : X) (dh dw a A c C : ℝ) (ha : 0 < a) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
    (hballLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (a * R ^ dh) ≤ μ (Metric.ball x R))
    (hballUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (A * R ^ dh))
    (hlower : ∀ t > 0, ∀ x y,
      c * t ^ (-(dh / dw)) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
    (hupper : ∀ t > 0, ∀ x y,
      p t x y ≤ C * t ^ (-(dh / dw)) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1))))) :
    let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
    let hn := HeatTailDilation.heat_nonneg p (dh / dw) dw c C hc hlower
    let hu := SubGaussianKernelBounds.uniform_upper p (dh / dw) dw c C hc.le hC.le hupper
    ∀ u : RieszSobolev.Sobolev μ γ p hp,
      Continuous (fun t : ℝ≥0 => operator μ γ p hp hn hmass hsym hCK (dh / dw) C hu t u) := by
  let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
  let hn := HeatTailDilation.heat_nonneg p (dh / dw) dw c C hc hlower
  let hu := SubGaussianKernelBounds.uniform_upper p (dh / dw) dw c C hc.le hC.le hupper
  dsimp only
  intro u
  exact continuous_orbit μ γ p hp hn hmass hsym hCK (dh / dw) C hu
    (HeatL2C0.continuous_orbit_of_ahlfors μ p hp hmass hsym hCK o dh dw a A c C ha hdw hc hC
      hballLower hballUpper hlower hupper) u

end BCCK.RieszSobolevHeat
