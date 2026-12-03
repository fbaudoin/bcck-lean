module
public import BCCK.GivenGaussianCoordinates
public import BCCK.FiniteWienerPolynomials
/-! # Law-backed original-noise L² coordinate realization

Literal original Gaussian coordinates give an actual pullback isometry. The
proved equality of coordinate/all-W information and measurable factorization
prove it is onto the original noise-generated L² subspace. No sample-space
isomorphism or completeness of all ambient randomness is asserted.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GivenGaussianCoordinateRealization
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

omit [P.IsComplete] in
/-- The literal original coordinate map preserves its proved product law. -/
theorem measurePreserving : MeasurePreserving (GivenGaussianCoordinates.coordinates D basis)
    P (GaussianProductMix.law ι) :=
  ⟨GivenGaussianCoordinates.measurable_coordinates D basis,
    (GivenGaussianCoordinates.hasLaw_coordinates D basis).map_eq⟩

/-- Genuine L² pullback along the original coordinate map. -/
def pullback : Lp ℝ 2 (GaussianProductMix.law ι) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving D basis)

omit [P.IsComplete] in
/-- Chosen representatives retain the literal pullback formula AE. -/
theorem pullback_ae (f : Lp ℝ 2 (GaussianProductMix.law ι)) :
    pullback D basis f =ᵐ[P] (fun ω ↦ f (GivenGaussianCoordinates.coordinates D basis ω)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving D basis)

/-- Every product-coordinate L² class carries original source-noise information. -/
theorem pullback_mem (f : Lp ℝ 2 (GaussianProductMix.law ι)) :
    pullback D basis f ∈ FiniteWienerPolynomials.NoiseL2 D := by
  change pullback D basis f ∈ lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P
  rw [← GivenGaussianCoordinates.lpMeas_eq_source D basis]
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  have hm : StronglyMeasurable[GivenGaussianCoordinates.sigma D basis]
      (fun ω ↦ f (GivenGaussianCoordinates.coordinates D basis ω)) :=
    (Lp.stronglyMeasurable f).comp_measurable
      (comap_measurable (GivenGaussianCoordinates.coordinates D basis))
  exact hm.aestronglyMeasurable.congr (pullback_ae D basis f).symm

/-- The actual original pullback, restricted to its proved noise-generated range. -/
def intoNoise : Lp ℝ 2 (GaussianProductMix.law ι) →ₗᵢ[ℝ]
    FiniteWienerPolynomials.NoiseL2 D where
  toFun f := ⟨pullback D basis f, pullback_mem D basis f⟩
  map_add' f g := Subtype.ext ((pullback D basis).map_add f g)
  map_smul' c f := Subtype.ext ((pullback D basis).map_smul c f)
  norm_map' f := (pullback D basis).norm_map f

/-- Actual measurable factorization proves onto; no representation is postulated. -/
theorem surjective_intoNoise : Function.Surjective (intoNoise D basis) := by
  intro F
  have hF : AEStronglyMeasurable[GivenGaussianCoordinates.sigma D basis] (F : Lp ℝ 2 P) P := by
    apply (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp
    change (F : Lp ℝ 2 P) ∈ GivenGaussianCoordinates.coordinateSpace D basis
    rw [GivenGaussianCoordinates.lpMeas_eq_source D basis]
    exact F.property
  obtain ⟨g, hg, he⟩ := hF.stronglyMeasurable_mk.exists_eq_measurable_comp
  have hcomp : MemLp (g ∘ GivenGaussianCoordinates.coordinates D basis) 2 P := by
    rw [← he]
    exact (memLp_congr_ae hF.ae_eq_mk).mp (Lp.memLp (F : Lp ℝ 2 P))
  have hgLp : MemLp g 2 (GaussianProductMix.law ι) := by
    have h := (memLp_map_measure_iff hg.aestronglyMeasurable
      (measurePreserving D basis).measurable.aemeasurable).mpr hcomp
    rwa [(measurePreserving D basis).map_eq] at h
  refine ⟨hgLp.toLp g, Subtype.ext ?_⟩
  apply Lp.ext
  have hto : (fun ω ↦ (hgLp.toLp g) (GivenGaussianCoordinates.coordinates D basis ω))
      =ᵐ[P] (g ∘ GivenGaussianCoordinates.coordinates D basis) :=
    (measurePreserving D basis).quasiMeasurePreserving.ae (MemLp.coeFn_toLp hgLp)
  exact (pullback_ae D basis (hgLp.toLp g)).trans
    (hto.trans (by simpa only [← he] using hF.ae_eq_mk.symm))

/-- Product L² is equivalent to original all-W L², on the same given Ω/P. -/
def equivalence : Lp ℝ 2 (GaussianProductMix.law ι) ≃ₗᵢ[ℝ]
    FiniteWienerPolynomials.NoiseL2 D :=
  LinearIsometryEquiv.ofSurjective (intoNoise D basis) (surjective_intoNoise D basis)
/-- The onto equivalence remains literal coordinate pullback AE. -/
theorem equivalence_ae (f : Lp ℝ 2 (GaussianProductMix.law ι)) :
    ((equivalence D basis f : FiniteWienerPolynomials.NoiseL2 D) : Lp ℝ 2 P)
      =ᵐ[P] (fun ω ↦ f (GivenGaussianCoordinates.coordinates D basis ω)) :=
  pullback_ae D basis f

/-- Measurable scalar properties, including signs, transfer in BOTH directions. -/
theorem ae_property_iff (f : Lp ℝ 2 (GaussianProductMix.law ι))
    (p : ℝ → Prop) (hp : MeasurableSet {z | p z}) :
    (∀ᵐ ω ∂P, p (((equivalence D basis f : FiniteWienerPolynomials.NoiseL2 D) :
      Lp ℝ 2 P) ω)) ↔ ∀ᵐ x ∂GaussianProductMix.law ι, p (f x) := by
  have hc := ae_map_iff (μ := P) (measurePreserving D basis).measurable.aemeasurable
    (hp.preimage (Lp.stronglyMeasurable f).measurable)
  rw [(measurePreserving D basis).map_eq] at hc
  have he : (∀ᵐ ω ∂P, p (((equivalence D basis f : FiniteWienerPolynomials.NoiseL2 D) :
      Lp ℝ 2 P) ω)) ↔ ∀ᵐ ω ∂P, p (f (GivenGaussianCoordinates.coordinates D basis ω)) :=
    Filter.eventually_congr ((equivalence_ae D basis f).mono (fun ω h ↦ by rw [h]))
  exact he.trans hc.symm
end BCCK.GivenGaussianCoordinateRealization
