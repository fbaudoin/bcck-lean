module
public import BCCK.GivenWickAverage
public import BCCK.GivenNoiseSigma
public import BCCK.GaussianProductMix
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Function.FactorsThrough
/-! # Actual original Gaussian basis coordinates

The literal coordinates of the given isonormal noise have the genuine standard
Gaussian product law. Their closed L² information equals the original all-W
information. The basis index is arbitrary; no countability, sample-space
replacement, or equality of uncompleted raw sigma algebras is assumed.

This file concerns only the law of the coordinates and the information they generate.
It does not identify Gaussian damping with the product mixing operator.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GivenGaussianCoordinates
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Literal original given-W coordinates, with no replacement of Ω/P. -/
def coordinates (ω : Ω) (i : ι) : ℝ := D.W (basis i) ω

omit [CompleteSpace H] [P.IsComplete] in
theorem measurable_coordinates : Measurable (coordinates D basis) :=
  measurable_pi_iff.mpr (fun i ↦ D.measurable (basis i))

omit [CompleteSpace H] [P.IsComplete] in
theorem coordinate_law (i : ι) :
    HasLaw (fun ω ↦ coordinates D basis ω i) (gaussianReal 0 1) P := by
  have h := (GivenWickAverage.law D (basis i)).congr (D.noise_ae (basis i)).symm
  simpa only [coordinates, basis.orthonormal.norm_eq_one i, one_pow, Real.toNNReal_one] using h

omit [CompleteSpace H] [P.IsComplete] in
theorem independent_coordinates :
    iIndepFun (fun i ω ↦ coordinates D basis ω i) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hc (i j : ι) (hij : i ≠ j) : cov[D.W (basis i),D.W (basis j);P] = 0 := by
    rw [covariance_eq_sub (D.memLp (basis i)) (D.memLp (basis j)), D.centered, D.centered,
      mul_zero, sub_zero]
    simpa only [Pi.mul_apply] using (D.pairing (basis i) (basis j)).trans
      (basis.orthonormal.inner_eq_zero hij)
  have hg : IsGaussianProcess (fun q : (i : ι) × Unit ↦ D.W (basis q.1)) P :=
    D.gaussian.comp_right (fun q : (i : ι) × Unit ↦ basis q.1)
  have hi : iIndepFun (fun i ω (_ : Unit) ↦ D.W (basis i) ω) P :=
    hg.iIndepFun_of_covariance_eq_zero
      (fun i _ ↦ (D.measurable (basis i)).aemeasurable)
      (fun i j hij _ _ ↦ hc i j hij)
  exact hi.comp (fun _ (f : Unit → ℝ) ↦ f ()) (fun _ ↦ measurable_pi_apply ())

omit [CompleteSpace H] [P.IsComplete] in
/-- The ORIGINAL coordinates have the genuine whole product law, for arbitrary basis index. -/
theorem hasLaw_coordinates :
    HasLaw (coordinates D basis) (GaussianProductMix.law ι) P :=
  (independent_coordinates D basis).hasLaw_infinitePi (coordinate_law D basis)
    (measurable_coordinates D basis).aemeasurable

@[instance_reducible]
def sigma : MeasurableSpace Ω :=
  MeasurableSpace.comap (coordinates D basis) (inferInstance : MeasurableSpace (ι → ℝ))

omit [CompleteSpace H] [P.IsComplete] in
theorem sigma_le : sigma D basis ≤ mΩ := (measurable_coordinates D basis).comap_le

/-- Original L² noise restricted to its actual basis-coordinate information. -/
def coordinateSpace : Submodule ℝ (Lp ℝ 2 P) := lpMeas ℝ ℝ (sigma D basis) 2 P

omit [CompleteSpace H] [P.IsComplete] in
theorem noise_mem_coordinateSpace (f : TemporalNoise.Space H) :
    D.isometry f ∈ coordinateSpace D basis := by
  let M : Submodule ℝ (TemporalNoise.Space H) :=
    (coordinateSpace D basis).comap D.isometry.toLinearMap
  have hm : IsClosed (M : Set (TemporalNoise.Space H)) :=
    (isClosed_aestronglyMeasurable (sigma_le D basis)).preimage D.isometry.continuous
  have hbase : Submodule.span ℝ (range basis) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D.isometry (basis i) ∈ lpMeas ℝ ℝ (sigma D basis) 2 P
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    have hi : Measurable[sigma D basis] (fun ω ↦ D.W (basis i) ω) :=
      (measurable_pi_apply i).comp (comap_measurable (coordinates D basis))
    exact hi.aestronglyMeasurable.congr (D.noise_ae (basis i)).symm
  have htop : (Submodule.span ℝ (range basis)).topologicalClosure ≤ M :=
    (Submodule.span ℝ (range basis)).topologicalClosure_minimal hbase hm
  rw [basis.dense_span] at htop
  exact htop (show f ∈ (⊤ : Submodule ℝ (TemporalNoise.Space H)) from trivial)

omit [CompleteSpace H] [P.IsComplete] in
theorem source_aestronglyMeasurable (f : TemporalNoise.Space H) :
    AEStronglyMeasurable[sigma D basis] (D.W f) P :=
  (mem_lpMeas_iff_aestronglyMeasurable.mp (noise_mem_coordinateSpace D basis f)).congr
    (D.noise_ae f)

omit [CompleteSpace H] [P.IsComplete] in
theorem sigma_le_source : sigma D basis ≤ GivenNoiseSigma.sourceSigma D := by
  rw [sigma, MeasurableSpace.comap_process_pi]
  exact iSup_le (fun i ↦ le_iSup_of_le (basis i) le_rfl)

omit [CompleteSpace H] [P.IsComplete] in
theorem source_le_augment : GivenNoiseSigma.sourceSigma D ≤
    PAM.IndependenceCompletion.augment (sigma D basis) P := by
  apply iSup_le
  intro f
  have ha := source_aestronglyMeasurable D basis f
  have hm : Measurable[PAM.IndependenceCompletion.augment (sigma D basis) P] (D.W f) :=
    ha.measurable_mk.eventuallyMeasurable_of_eventuallyEq ha.ae_eq_mk
  exact hm.comap_le

omit [CompleteSpace H] in
/-- Equality of actual L² information, without a false equality of raw sigma algebras. -/
theorem lpMeas_eq_source : coordinateSpace D basis =
    lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P := by
  apply le_antisymm
  · intro f hf
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono (sigma_le_source D basis))
  · have haug := GivenNoiseSigma.lpMeas_augment_eq (P := P) (sigma D basis) (sigma_le D basis)
    intro f hf
    change f ∈ lpMeas ℝ ℝ (sigma D basis) 2 P
    rw [← haug]
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono (source_le_augment D basis))

end BCCK.GivenGaussianCoordinates
