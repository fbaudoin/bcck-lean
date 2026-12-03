module

public import BCCK.HeatKernelCompositionLaw

/-! # All-point CK from actual transition laws and conditional Markov data

For three actual process sections, the first and final transition laws and
the conditional Markov identity imply weak composition. Transition laws for
the middle time from every starting point supply unit second-row masses.
Fubini, uniqueness of densities, and continuity then prove literal CK.

This is an interface theorem, not yet a formalization of the source's complete
Dirichlet-form/Hunt-process standing assumption. The conditional identity must
still be extracted from a formal strong Markov contract; it is not a CK axiom.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.HeatMarkovChapman

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] [Measure.IsOpenPosMeasure μ]
  (P : X → Measure Ω) [∀ z, IsProbabilityMeasure (P z)]

/-- Source-type density laws and a genuine conditional transition imply literal CK at each x,y. -/
theorem chapmanKolmogorov
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (x : X) [SigmaFinite ((P x).trim hm)]
    (U T V : Ω → X) (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V)
    (K L M : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hL : Measurable (Function.uncurry L))
    (hM : Measurable (Function.uncurry M))
    (hKn : ∀ z y, 0 ≤ K z y) (hLn : ∀ z y, 0 ≤ L z y) (hMn : ∀ z y, 0 ≤ M z y)
    (hLc : Continuous (Function.uncurry L)) (hMc : Continuous (Function.uncurry M))
    (B : ℝ) (hbound : ∀ z y, ‖L z y‖ ≤ B)
    (hUlaw : ∀ A : Set X, MeasurableSet A →
      (P x).real (U ⁻¹' A) = ∫ y in A, K x y ∂μ)
    (hTlaw : ∀ z, ∀ A : Set X, MeasurableSet A →
      (P z).real (T ⁻¹' A) = ∫ y in A, L z y ∂μ)
    (hVlaw : ∀ A : Set X, MeasurableSet A →
      (P x).real (V ⁻¹' A) = ∫ y in A, M x y ∂μ)
    (hMarkov : ∀ A : Set X, MeasurableSet A →
      ((P x)[(fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (V ω)) | m]) =ᵐ[P x]
        (fun ω ↦ ∫ y in A, L (U ω) y ∂μ)) :
    ∀ y, Integrable (fun z ↦ K x z * L z y) μ ∧
      (∫ z, K x z * L z y ∂μ) = M x y := by
  let : MeasurableSpace Ω := mΩ
  have hKmass := HeatTransitionExpectation.row_mass μ (P x) U K x hUlaw
  have hMmass := HeatTransitionExpectation.row_mass μ (P x) V M x hVlaw
  have hLmass : ∀ z, (∫ y, L z y ∂μ) = 1 := fun z ↦
    HeatTransitionExpectation.row_mass μ (P z) T L z (hTlaw z)
  have hKi : Integrable (K x) μ := by
    by_contra hnot
    rw [integral_undef hnot] at hKmass
    norm_num at hKmass
  have hMi : Integrable (M x) μ := by
    by_contra hnot
    rw [integral_undef hnot] at hMmass
    norm_num at hMmass
  have hw := HeatKernelCompositionLaw.weak_of_conditional μ (P x) m hm U V hU hV
    K L M hK hL hM hKn hMn x hUlaw hVlaw hMarkov
  have hae := HeatKernelCompositionLaw.ae_density μ L hL hLn hLmass
    (K x) hKi (hKn x) (M x) hMi hw
  have heq := Measure.eq_of_ae_eq hae
    (HeatKernelPointwise.continuous_convolution μ L hLc B hbound (K x) hKi)
    (hMc.comp (continuous_const.prodMk continuous_id))
  intro y
  exact ⟨HeatKernelPointwise.integrable_convolution μ L hLc B hbound (K x) hKi y,
    congrFun heq y⟩

end BCCK.HeatMarkovChapman
