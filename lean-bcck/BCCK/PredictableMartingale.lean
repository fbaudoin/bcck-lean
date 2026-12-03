module

public import BCCK.PredictablePast
public import Mathlib.Probability.Martingale.Basic

/-! # The actual predictable stochastic integral is a martingale

Actual horizon contraction, proved past adaptation and future conditional
orthogonality give the genuine conditional-expectation martingale identity
for every conventional predictable square-integrable Hilbert-valued field.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.PredictableMartingale
open PredictableLocalization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

omit [CompleteSpace H] in
/-- Actual horizon restrictions are compatible with the time order. -/
theorem before_before (s t : ℝ≥0) (hst : s ≤ t) (f : PredictableSigma.Space basis) :
    before basis s (before basis t f) = before basis s f := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  change L2Indicator.contraction _ _ (L2Indicator.contraction _ _ f) = L2Indicator.contraction _ _ f
  rw [L2Indicator.contraction_comp]
  have hsub : (Ioi s ×ˢ (univ : Set (IsonormalConstruction.Sample ι)))ᶜ ⊆ (Ioi t ×ˢ univ)ᶜ := by
    intro p hp ht
    exact hp ⟨lt_of_le_of_lt hst ht.1, mem_univ _⟩
  have he := inter_eq_left.mpr hsub
  have hcongr {S T : Set (ℝ≥0 × IsonormalConstruction.Sample ι)} (he : S = T)
      (hS : MeasurableSet S) (hT : MeasurableSet T) :
      L2Indicator.contraction S hS f = L2Indicator.contraction T hT f := by
    subst T
    rfl
  exact hcongr he _ _

/-- The actual original-law L² stochastic horizon value. -/
def value (f : PredictableSigma.Space basis) (t : ℝ≥0) : Lp ℝ 2 (IsonormalConstruction.law ι) :=
  PredictableIntegral.integral basis (before basis t f)

/-- Every original chosen horizon representative is measurable in the completed natural past. -/
theorem measurable_value (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    Measurable[TemporalNoise.filtration basis (t : ℝ)]
      (value basis f t : IsonormalConstruction.Sample ι → ℝ) :=
  PredictablePast.measurable_before_integral basis t f

/-- Actual stochastic horizon values are genuinely integrable. -/
theorem integrable_value (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    Integrable (value basis f t : IsonormalConstruction.Sample ι → ℝ) (IsonormalConstruction.law ι) :=
  memLp_one_iff_integrable.mp ((Lp.memLp (value basis f t)).mono_exponent one_le_two)

/-- The later stochastic value is its actual future part plus the actual earlier stochastic value. -/
theorem value_split (f : PredictableSigma.Space basis) (s t : ℝ≥0) (hst : s ≤ t) :
    value basis f t = PredictableIntegral.integral basis (after basis s (before basis t f)) + value basis f s := by
  have he := congrArg (PredictableIntegral.integral basis)
    (after_add_before basis s (before basis t f))
  rw [map_add, before_before basis s t hst] at he
  exact he.symm

/-- Actual conditional L² expectation of an earlier measurable value is that same original L² class. -/
theorem condExpL2_value_self (f : PredictableSigma.Space basis) (s : ℝ≥0) :
    (condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (s : ℝ)) (value basis f s) :
      Lp ℝ 2 (IsonormalConstruction.law ι)) = value basis f s := by
  let : Fact (TemporalNoise.filtration basis (s : ℝ) ≤
      (inferInstance : MeasurableSpace (IsonormalConstruction.Sample ι))) :=
    ⟨(TemporalNoise.filtration basis).le (s : ℝ)⟩
  have hm : value basis f s ∈ lpMeas ℝ ℝ (TemporalNoise.filtration basis (s : ℝ)) 2
      (IsonormalConstruction.law ι) :=
    (measurable_value basis f s).stronglyMeasurable.aestronglyMeasurable
  have he := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (K := lpMeas ℝ ℝ (TemporalNoise.filtration basis (s : ℝ)) 2 (IsonormalConstruction.law ι))
    ⟨value basis f s, hm⟩
  exact congrArg Subtype.val he

/-- The genuine original-law L² conditional expectation of a later horizon value is the earlier value. -/
theorem condExpL2_value (f : PredictableSigma.Space basis) (s t : ℝ≥0) (hst : s ≤ t) :
    (condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (s : ℝ)) (value basis f t) :
      Lp ℝ 2 (IsonormalConstruction.law ι)) = value basis f s := by
  rw [value_split basis f s t hst, map_add, condExpL2_after_zero]
  simpa only [zero_add] using condExpL2_value_self basis f s

/-- The literal conditional-expectation function has the correct a.s. original horizon representative. -/
theorem condExp_value (f : PredictableSigma.Space basis) (s t : ℝ≥0) (hst : s ≤ t) :
    (IsonormalConstruction.law ι)[(value basis f t : IsonormalConstruction.Sample ι → ℝ) |
      TemporalNoise.filtration basis (s : ℝ)] =ᵐ[IsonormalConstruction.law ι]
      (value basis f s : IsonormalConstruction.Sample ι → ℝ) := by
  have he := (Lp.memLp (value basis f t)).condExpL2_ae_eq_condExp
    (𝕜 := ℝ) ((TemporalNoise.filtration basis).le (s : ℝ))
  rw [Lp.toLp_coeFn] at he
  change (fun ω ↦ (condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (s : ℝ))
    (value basis f t) : Lp ℝ 2 (IsonormalConstruction.law ι)) ω) =ᵐ[_] _ at he
  rw [condExpL2_value basis f s t hst] at he
  exact he.symm

/-- The actual stochastic horizon process is a genuine martingale for the actual completed natural filtration. -/
theorem martingale (f : PredictableSigma.Space basis) :
    Martingale (fun t : ℝ≥0 ↦ (value basis f t : IsonormalConstruction.Sample ι → ℝ))
      (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) := by
  refine ⟨fun t ↦ (measurable_value basis f t).stronglyMeasurable, ?_⟩
  intro s t hst
  exact condExp_value basis f s t hst

/-- The actual stochastic horizon process starts at the zero L² class. -/
theorem value_zero (f : PredictableSigma.Space basis) : value basis f 0 = 0 := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  let A : Set (ℝ≥0 × IsonormalConstruction.Sample ι) := (Ioi (0 : ℝ≥0) ×ˢ univ)ᶜ
  have hA : MeasurableSet A := (measurableSet_after basis 0).compl
  have he : A = {0} ×ˢ univ := by
    ext p
    simp only [A, mem_compl_iff, mem_prod, mem_Ioi, mem_univ, and_true, mem_singleton_iff]
    exact ⟨fun hn ↦ le_antisymm (le_of_not_gt hn) zero_le, fun hz ↦ by rw [hz]; exact lt_irrefl _⟩
  have hnull : PredictableSigma.measure basis A = 0 := by rw [he]; exact PredictableDensity.measure_bottom basis
  have hae : ∀ᵐ p ∂PredictableSigma.measure basis, p ∉ A := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  have hzero : before basis 0 f = 0 := by
    change L2Indicator.contraction A hA f = 0
    apply Lp.ext
    filter_upwards [L2Indicator.contraction_ae A hA f, hae,
      Lp.coeFn_zero H 2 (PredictableSigma.measure basis)] with p hp hnot hz
    rw [hp, indicator_of_notMem hnot, hz, Pi.zero_apply]
  change PredictableIntegral.integral basis (before basis 0 f) = 0
  rw [hzero, map_zero]

end BCCK.PredictableMartingale
