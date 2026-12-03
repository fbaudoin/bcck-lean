module

public import PAM.ElementaryHorizon
public import PAM.PredictableOrthogonality

/-!
# Arbitrary past tests for elementary stochastic increments

Actual interval clipping keeps the original coefficient and site. Every
square-integrable variable measurable in the completed past is orthogonal to
the clipped future integral, with product integrability proved before exchange.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.ElementaryMartingale

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Restriction of an atom to a deterministic interval, with unchanged original coefficient. -/
def intervalAtom (s t : ℝ≥0) (A : IntrinsicSimpleIntegral.Atom N) :
    IntrinsicSimpleIntegral.Atom N where
  left := max A.left s
  right := max (max A.left s) (min A.right t)
  ordered := le_max_left _ _
  site := A.site
  coefficient := A.coefficient
  measurable := A.measurable.mono
    ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).mono (le_max_left _ _)) le_rfl
  memLp := A.memLp

/-- Actual finite presentation for interval-clipped elementary increments. -/
def intervalRaw (s t : ℝ≥0) : IntrinsicSimpleIntegral.Raw N →ₗ[ℝ]
    IntrinsicSimpleIntegral.Raw N :=
  Finsupp.linearCombination ℝ (fun A ↦ Finsupp.single (intervalAtom N s t A) 1)

/-- An interval-clipped atom is exactly the difference of its horizon-clipped integrals. -/
theorem atomIntegral_interval {s t : ℝ≥0} (hst : s ≤ t)
    (A : IntrinsicSimpleIntegral.Atom N) (ω : Ω) :
    IntrinsicSimpleIntegral.atomIntegral N (intervalAtom N s t A) ω =
      IntrinsicSimpleIntegral.atomIntegral N (ElementaryHorizon.clipAtom N t A) ω -
      IntrinsicSimpleIntegral.atomIntegral N (ElementaryHorizon.clipAtom N s A) ω := by
  rw [ElementaryHorizon.atomIntegral_clip, ElementaryHorizon.atomIntegral_clip]
  by_cases hrs : A.right ≤ s
  · have hrt := hrs.trans hst
    have hls := A.ordered.trans hrs
    have hlt := hls.trans hst
    have hd : min A.right t ≤ max A.left s := (min_le_left _ _).trans
      (hrs.trans (le_max_right _ _))
    simp only [IntrinsicSimpleIntegral.atomIntegral, intervalAtom]
    rw [max_eq_left hd]
    simp [min_eq_left hrs, min_eq_left hrt, min_eq_left hls, min_eq_left hlt]
  · by_cases htl : t ≤ A.left
    · have hsl := hst.trans htl
      have htr := htl.trans A.ordered
      have hsr := hsl.trans A.ordered
      have hd : min A.right t ≤ max A.left s := (min_le_right _ _).trans
        (htl.trans (le_max_left _ _))
      simp only [IntrinsicSimpleIntegral.atomIntegral, intervalAtom]
      rw [max_eq_left hd]
      simp [min_eq_right htr, min_eq_right hsr, min_eq_right htl, min_eq_right hsl]
    · have hsr : s ≤ A.right := le_of_not_ge hrs
      have hlt : A.left ≤ t := le_of_not_ge htl
      have hd : max A.left s ≤ min A.right t :=
        max_le (le_min A.ordered hlt) (le_min hsr hst)
      simp only [IntrinsicSimpleIntegral.atomIntegral, intervalAtom, max_eq_right hd]
      by_cases hls : A.left ≤ s
      · simp only [max_eq_right hls, min_eq_left hlt, min_eq_left hls, min_eq_right hsr]
        ring
      · have hsl : s ≤ A.left := le_of_not_ge hls
        simp only [max_eq_left hsl, min_eq_left hlt, min_eq_right hsl, min_eq_right hsr]
        ring

/-- The exact integral map of interval clipping is a finite sum of its actual atoms. -/
theorem rawIntegralMap_interval (s t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N) :
    IntrinsicSimpleIntegral.rawIntegralMap N (intervalRaw N s t r) =
      fun ω ↦ ∑ A ∈ r.support, r A *
        IntrinsicSimpleIntegral.atomIntegral N (intervalAtom N s t A) ω := by
  classical
  rw [intervalRaw, Finsupp.apply_linearCombination]
  simp only [Function.comp_def, IntrinsicSimpleIntegral.rawIntegralMap,
    Finsupp.linearCombination_single, one_smul]
  ext ω
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Actual interval clipping equals subtraction of the two original horizon integrals. -/
theorem rawIntegralMap_interval_eq_sub {s t : ℝ≥0} (hst : s ≤ t)
    (r : IntrinsicSimpleIntegral.Raw N) :
    IntrinsicSimpleIntegral.rawIntegralMap N (intervalRaw N s t r) =
      IntrinsicSimpleIntegral.rawIntegralMap N (ElementaryHorizon.clipRaw N t r) -
      IntrinsicSimpleIntegral.rawIntegralMap N (ElementaryHorizon.clipRaw N s r) := by
  classical
  ext ω
  rw [rawIntegralMap_interval, ElementaryHorizon.rawIntegralMap_clip,
    ElementaryHorizon.rawIntegralMap_clip]
  simp only [Pi.sub_apply, atomIntegral_interval N hst, mul_sub, Finset.sum_sub_distrib]

/-- Product integrability with any L² past test, before exchanging the finite sum. -/
theorem integrable_past_mul_interval (s t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N)
    (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) :
    Integrable (fun ω ↦ Z ω *
      IntrinsicSimpleIntegral.rawIntegralMap N (intervalRaw N s t r) ω) μ :=
  hZ.integrable_mul (IntrinsicSimpleIntegral.rawIntegralMap_memLp N _)

/-- Every arbitrary completed-past L² test has zero pairing with the future interval sum. -/
theorem past_mul_interval_integral_eq_zero (s t : ℝ≥0)
    (r : IntrinsicSimpleIntegral.Raw N) (Z : Ω → ℝ)
    (hZm : Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] Z)
    (hZ : MemLp Z 2 μ) :
    (∫ ω, Z ω * IntrinsicSimpleIntegral.rawIntegralMap N (intervalRaw N s t r) ω ∂μ) = 0 := by
  classical
  rw [rawIntegralMap_interval]
  simp_rw [Finset.mul_sum]
  have hi A : Integrable (fun ω ↦ Z ω *
      (r A * IntrinsicSimpleIntegral.atomIntegral N (intervalAtom N s t A) ω)) μ :=
    hZ.integrable_mul ((IntrinsicSimpleIntegral.atomIntegral_memLp N _).const_mul (r A))
  rw [integral_finsetSum _ (fun A _ ↦ hi A)]
  apply Finset.sum_eq_zero
  intro A hA
  have hz := PredictableOrthogonality.past_mul_step_integral_eq_zero
    N.W N.covariance N.measurable N.gaussian N.centered N.moment
    (intervalAtom N s t A).ordered A.site Z
    (fun ω ↦ r A * A.coefficient ω)
    (hZm.mono ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).mono
      (le_max_right A.left s)) le_rfl)
    ((intervalAtom N s t A).measurable.const_mul (r A)) (hZ) (A.memLp.const_mul (r A))
  simpa only [IntrinsicSimpleIntegral.atomIntegral, intervalAtom, mul_assoc] using hz

/-- The arbitrary-past test identity for the exact difference of horizon-clipped sums. -/
theorem past_mul_clipped_sub_integral_eq_zero {s t : ℝ≥0} (hst : s ≤ t)
    (r : IntrinsicSimpleIntegral.Raw N) (Z : Ω → ℝ)
    (hZm : Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] Z)
    (hZ : MemLp Z 2 μ) :
    (∫ ω, Z ω * (IntrinsicSimpleIntegral.rawIntegralMap N
      (ElementaryHorizon.clipRaw N t r) ω - IntrinsicSimpleIntegral.rawIntegralMap N
        (ElementaryHorizon.clipRaw N s r) ω) ∂μ) = 0 := by
  have hz := past_mul_interval_integral_eq_zero N s t r Z hZm hZ
  rwa [rawIntegralMap_interval_eq_sub N hst] at hz

/-- The exact elementary horizon increment is orthogonal in L² to every
class admitting a strongly measurable representative in the completed past. -/
theorem inner_increment_zero {s t : ℝ≥0} (hst : s ≤ t)
    (r : IntrinsicSimpleIntegral.Raw N) (Z : Lp ℝ 2 μ)
    (hZ : AEStronglyMeasurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ s] Z μ) :
    inner ℝ Z (IntrinsicSimpleIntegral.integralMap N (ElementaryHorizon.clipRaw N t r) -
      IntrinsicSimpleIntegral.integralMap N (ElementaryHorizon.clipRaw N s r)) = 0 := by
  rw [L2Pairing.inner_eq_integral_mul]
  have hz := past_mul_clipped_sub_integral_eq_zero N hst r (hZ.mk Z)
    hZ.stronglyMeasurable_mk.measurable ((memLp_congr_ae hZ.ae_eq_mk).mp (Lp.memLp Z))
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [hZ.ae_eq_mk,
    Lp.coeFn_sub (IntrinsicSimpleIntegral.integralMap N (ElementaryHorizon.clipRaw N t r))
      (IntrinsicSimpleIntegral.integralMap N (ElementaryHorizon.clipRaw N s r)),
    IntrinsicSimpleIntegral.integralMap_ae_eq N (ElementaryHorizon.clipRaw N t r),
    IntrinsicSimpleIntegral.integralMap_ae_eq N (ElementaryHorizon.clipRaw N s r)]
    with ω hω hsub ht hs
  rw [hω, hsub, Pi.sub_apply, ht, hs]

end PAM.ElementaryMartingale
