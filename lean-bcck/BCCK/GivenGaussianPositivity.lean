module
public import BCCK.GivenGaussianMehler
public import BCCK.GaussianCountablePositivity
/-! # Positivity of actual Gaussian damping on the SAME original noise

The proved law-backed Mehler representation transfers genuine product
nonnegativity. For separable spatial Hilbert space, actual temporal separability
and actual basis countability transfer the proved countable-product strict
positivity, including finite/zero cases. No new given-noise law or sample-space
isomorphism, ambient Gaussian completeness, or target positivity premise occurs.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GivenGaussianPositivity
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "E" => GivenGaussianCoordinateRealization.equivalence D basis
local notation "B" => GivenGaussianCoordinateRealization.pullback D basis

include basis in
/-- Actual original damping preserves nonnegativity on ALL original noise L². -/
theorem damping_nonneg (s : ℝ≥0) (F : FiniteWienerPolynomials.NoiseL2 D)
    (hn : 0 ≤ᵐ[P] (F.val : Ω → ℝ)) :
    0 ≤ᵐ[P] (PAM.WienerDamping.damping G N s F.val : Ω → ℝ) := by
  let f := (E).symm F
  have hf : 0 ≤ᵐ[GaussianProductMix.law ι] f := by
    apply (GivenGaussianCoordinateRealization.ae_property_iff D basis f
      (fun z ↦ 0 ≤ z) measurableSet_Ici).mp
    change ∀ᵐ ω ∂P, 0 ≤ (((E) ((E).symm F)).val : Ω → ℝ) ω
    rw [(E).apply_symm_apply]
    exact hn
  have hQ := GaussianProductMix.operator_nonneg ι (Real.exp (-(s : ℝ)))
    (GivenGaussianMehler.correlation_bound s) f hf
  have hP := (GivenGaussianCoordinateRealization.ae_property_iff D basis
    (GaussianProductMix.operator ι (Real.exp (-(s : ℝ)))
      (GivenGaussianMehler.correlation_bound s) f) (fun z ↦ 0 ≤ z) measurableSet_Ici).mpr hQ
  have he := GivenGaussianMehler.damping_pullback D basis s f
  have hb : B f = F.val := congrArg Subtype.val ((E).apply_symm_apply F)
  rw [hb] at he
  rw [he]
  exact hP

include basis in
/-- Positive-time ORIGINAL damping improves positivity for every nonzero nonnegative noise class. -/
theorem damping_pos [TopologicalSpace.SeparableSpace H] (s : ℝ≥0) (hs : 0 < s)
    (F : FiniteWienerPolynomials.NoiseL2 D)
    (hn : 0 ≤ᵐ[P] (F.val : Ω → ℝ)) (hz : F ≠ 0) :
    ∀ᵐ ω ∂P, 0 < PAM.WienerDamping.damping G N s F.val ω := by
  have : TopologicalSpace.SeparableSpace (TemporalNoise.Space H) := TemporalNoise.separable_space
  have : Countable ι := PAM.CountableNoiseHilbert.countable_orthonormal basis basis.orthonormal
  let e := GivenGaussianCoordinateRealization.equivalence D basis
  let f := e.symm F
  have hf : 0 ≤ᵐ[GaussianProductMix.law ι] f := by
    apply (GivenGaussianCoordinateRealization.ae_property_iff D basis f
      (fun z ↦ 0 ≤ z) measurableSet_Ici).mp
    change ∀ᵐ ω ∂P, 0 ≤ ((e (e.symm F)).val : Ω → ℝ) ω
    rw [e.apply_symm_apply]
    exact hn
  have hf0 : f ≠ 0 := by
    intro he
    apply hz
    calc
      F = e f := (e.apply_symm_apply F).symm
      _ = 0 := by rw [he,map_zero]
  have ha : |Real.exp (-(s : ℝ))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact neg_neg_of_pos hs
  have hQ := GaussianCountablePositivity.operator_pos (Real.exp (-(s : ℝ))) ha f hf hf0
  have hP := (GivenGaussianCoordinateRealization.ae_property_iff D basis
    (GaussianProductMix.operator ι (Real.exp (-(s : ℝ))) ha.le f)
    (fun z ↦ 0 < z) measurableSet_Ioi).mpr hQ
  have he := GivenGaussianMehler.damping_pullback D basis s f
  have hb : GivenGaussianCoordinateRealization.pullback D basis f = F.val :=
    congrArg Subtype.val (e.apply_symm_apply F)
  rw [hb] at he
  rw [he]
  exact hP
end BCCK.GivenGaussianPositivity
