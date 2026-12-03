module

public import BCCK.HeatL2Operator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # The literal source transition-density formula and expectation transport

The input transition formula is on every measurable set, exactly as in item (v)
of the standing source assumption. Unit row mass and actual equality of measures
are derived, rather than supplied as additional heat-kernel axioms. A separate
lemma transports a genuine conditional Markov identity through actual laws.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.HeatTransitionExpectation

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (P : Measure Ω) [IsProbabilityMeasure P]
  (B : Ω → X) (hB : Measurable B) (K : X → X → ℝ)
  (hK : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y) (x : X)
  (htransition : ∀ A : Set X, MeasurableSet A →
    P.real (B ⁻¹' A) = ∫ y in A, K x y ∂μ)

include htransition
omit hB hK hn in
/-- The probability transition formula itself forces the literal row mass to be one. -/
theorem row_mass : (∫ y, K x y ∂μ) = 1 := by
  simpa only [preimage_univ, setIntegral_univ, probReal_univ] using
    (htransition univ MeasurableSet.univ).symm

include hB hK hn
omit hK in
/-- The source's real-valued set formula identifies the actual probability law with its density. -/
theorem law_eq : Measure.map B P = HeatL2Operator.rowMeasure μ K x := by
  have hmass : (∫ y, K x y ∂μ) = 1 := row_mass μ P B K x htransition
  have hi : Integrable (K x) μ := by
    by_contra hnot
    rw [integral_undef hnot] at hmass
    norm_num at hmass
  have hlin : (∫⁻ y, ENNReal.ofReal (K x y) ∂μ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (hn x)), hmass]
    norm_num
  have hprob : IsProbabilityMeasure (HeatL2Operator.rowMeasure μ K x) := by
    constructor
    rw [HeatL2Operator.rowMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hlin]
  let := hprob
  apply Measure.ext
  intro A hA
  apply (measureReal_eq_measureReal_iff).mp
  rw [map_measureReal_apply hB hA, htransition A hA]
  rw [HeatL2Operator.rowMeasure, withDensity_real_apply _ hA]
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Filter.Eventually.of_forall (fun y ↦ hn x y)),
    ENNReal.toReal_ofReal (integral_nonneg (fun y ↦ hn x y))]

/-- Every measurable real observable has the literal kernel expectation, including undefined integrals. -/
theorem expectation (f : X → ℝ) (hf : Measurable f) :
    (∫ ω, f (B ω) ∂P) = ∫ y, K x y * f y ∂μ := by
  rw [← integral_map_of_stronglyMeasurable hB hf.stronglyMeasurable,
    law_eq μ P B hB K hn x htransition]
  exact HeatL2Operator.integral_rowMeasure μ K hK hn f x

end BCCK.HeatTransitionExpectation

namespace BCCK.HeatTransitionExpectation

variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (P : Measure Ω) [IsProbabilityMeasure P]

/-- A genuine conditional transition identity and actual laws give weak heat composition.
The conditional expectation is the existing Mathlib operator; no CK premise is used. -/
theorem weak_composition (m : MeasurableSpace Ω) (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    (U V : Ω → X) (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V)
    (K L M : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hM : Measurable (Function.uncurry M))
    (hKn : ∀ x y, 0 ≤ K x y) (hMn : ∀ x y, 0 ≤ M x y) (x : X)
    (hUlaw : ∀ A : Set X, MeasurableSet A → P.real (U ⁻¹' A) = ∫ y in A, K x y ∂μ)
    (hVlaw : ∀ A : Set X, MeasurableSet A → P.real (V ⁻¹' A) = ∫ y in A, M x y ∂μ)
    (f : X → ℝ) (hf : Measurable f)
    (hLf : Measurable (fun z ↦ ∫ y, L z y * f y ∂μ))
    (hMarkov : (P[(fun ω ↦ f (V ω)) | m]) =ᵐ[P]
      (fun ω ↦ ∫ y, L (U ω) y * f y ∂μ)) :
    (∫ y, M x y * f y ∂μ) = ∫ z, K x z * (∫ y, L z y * f y ∂μ) ∂μ := by
  let : MeasurableSpace Ω := mΩ
  calc
    _ = ∫ ω, f (V ω) ∂P := (expectation μ P V hV M hM hMn x hVlaw f hf).symm
    _ = ∫ ω, (P[(fun ω ↦ f (V ω)) | m]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (∫ y, L (U ω) y * f y ∂μ) ∂P := integral_congr_ae hMarkov
    _ = _ := expectation μ P U hU K hK hKn x hUlaw _ hLf

end BCCK.HeatTransitionExpectation
