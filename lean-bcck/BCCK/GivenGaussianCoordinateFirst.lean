module
public import BCCK.GivenGaussianCoordinateRealization
/-! # Original first Gaussian space in genuine product coordinates

The original L² isometry is transported through the PROVED law-backed onto
coordinate realization. Its actual marginal Gaussian laws and basis-coordinate
representatives are derived. Equality of two continuous linear maps on the
dense original basis proves copied mixing is linear on every original test.
No Gaussian law, pointwise linear representative, or mixing identity is supplied.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GivenGaussianCoordinateFirst
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The original first Gaussian space, in its proved original all-W range. -/
def original : TemporalNoise.Space H →ₗᵢ[ℝ] FiniteWienerPolynomials.NoiseL2 D where
  toFun v := ⟨D.isometry v, by
    change D.isometry v ∈ lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P
    rw [← GivenGaussianCoordinates.lpMeas_eq_source D basis]
    exact GivenGaussianCoordinates.noise_mem_coordinateSpace D basis v⟩
  map_add' v w := Subtype.ext (D.isometry.map_add v w)
  map_smul' c v := Subtype.ext (D.isometry.map_smul c v)
  norm_map' v := D.isometry.norm_map v

/-- The actual first Gaussian space in the genuine coordinate product L². -/
def first : TemporalNoise.Space H →ₗᵢ[ℝ] Lp ℝ 2 (GaussianProductMix.law ι) :=
  (GivenGaussianCoordinateRealization.equivalence D basis).symm.toLinearIsometry.comp
    (original D basis)

/-- Pullback returns the ORIGINAL isonormal class, exactly. -/
theorem pullback_first (v : TemporalNoise.Space H) :
    GivenGaussianCoordinateRealization.pullback D basis (first D basis v) = D.isometry v :=
  congrArg Subtype.val ((GivenGaussianCoordinateRealization.equivalence D basis).apply_symm_apply
    (original D basis v))

/-- Literal original coordinates retain each original isonormal test AE. -/
theorem first_comp_coordinates (v : TemporalNoise.Space H) :
    (fun ω ↦ first D basis v (GivenGaussianCoordinates.coordinates D basis ω)) =ᵐ[P]
      D.isometry v := by
  have h := GivenGaussianCoordinateRealization.pullback_ae D basis (first D basis v)
  rw [pullback_first] at h
  exact h.symm

/-- The coordinate-space Gaussian marginal law is derived from the original law. -/
theorem law (v : TemporalNoise.Space H) :
    HasLaw (first D basis v : (ι → ℝ) → ℝ) (gaussianReal 0 (‖v‖ ^ 2).toNNReal)
      (GaussianProductMix.law ι) := by
  refine ⟨(Lp.stronglyMeasurable _).measurable.aemeasurable, ?_⟩
  have h := (GivenWickAverage.law D v).congr (first_comp_coordinates D basis v)
  calc
    (GaussianProductMix.law ι).map (first D basis v) =
        (P.map (GivenGaussianCoordinates.coordinates D basis)).map (first D basis v) :=
      congrArg (fun ν ↦ ν.map (first D basis v))
        (GivenGaussianCoordinateRealization.measurePreserving D basis).map_eq.symm
    _ = _ := by
      rw [Measure.map_map (Lp.stronglyMeasurable _).measurable
        (GivenGaussianCoordinates.measurable_coordinates D basis)]
      exact h.map_eq

/-- Every original basis vector becomes its literal scalar product coordinate AE. -/
theorem first_basis (i : ι) :
    first D basis (basis i) =ᵐ[GaussianProductMix.law ι] (fun x ↦ x i) := by
  have h := ae_map_iff (μ := P)
    (GivenGaussianCoordinates.measurable_coordinates D basis).aemeasurable
    (measurableSet_eq_fun (Lp.stronglyMeasurable (first D basis (basis i))).measurable
      (measurable_pi_apply i))
  rw [(GivenGaussianCoordinateRealization.measurePreserving D basis).map_eq] at h
  apply h.mpr
  exact (first_comp_coordinates D basis (basis i)).trans (D.noise_ae (basis i))
/-- The actual mixed-coordinate pullback, as a continuous linear map. -/
def mixed (a : ℝ) (ha : |a| ≤ 1) : TemporalNoise.Space H →L[ℝ]
    Lp ℝ 2 ((GaussianProductMix.law ι).prod (GaussianProductMix.law ι)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _
    (GaussianProductMix.measurePreserving_mix ι a ha)).toContinuousLinearMap.comp
      (first D basis).toContinuousLinearMap

/-- The actual linear combination of the independent first-space copies. -/
def split (a : ℝ) : TemporalNoise.Space H →L[ℝ]
    Lp ℝ 2 ((GaussianProductMix.law ι).prod (GaussianProductMix.law ι)) :=
  a • (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst).toContinuousLinearMap.comp
    (first D basis).toContinuousLinearMap +
  Real.sqrt (1-a^2) •
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd measurePreserving_snd).toContinuousLinearMap.comp
      (first D basis).toContinuousLinearMap

/-- The mixed L² class has the genuine literal copied representative AE. -/
theorem mixed_ae (a : ℝ) (ha : |a| ≤ 1) (v : TemporalNoise.Space H) :
    mixed D basis a ha v =ᵐ[(GaussianProductMix.law ι).prod (GaussianProductMix.law ι)]
      (fun q ↦ first D basis v (GaussianProductMix.mix a q)) :=
  Lp.coeFn_compMeasurePreserving _ (GaussianProductMix.measurePreserving_mix ι a ha)

/-- The split L² class has the genuine literal independent-copy representative AE. -/
theorem split_ae (a : ℝ) (v : TemporalNoise.Space H) :
    split D basis a v =ᵐ[(GaussianProductMix.law ι).prod (GaussianProductMix.law ι)]
      (fun q ↦ a * first D basis v q.1 + Real.sqrt (1-a^2) * first D basis v q.2) := by
  let F := Lp.compMeasurePreserving Prod.fst
    (measurePreserving_fst (μ := GaussianProductMix.law ι)
      (ν := GaussianProductMix.law ι)) (first D basis v)
  let G := Lp.compMeasurePreserving Prod.snd
    (measurePreserving_snd (μ := GaussianProductMix.law ι)
      (ν := GaussianProductMix.law ι)) (first D basis v)
  filter_upwards [Lp.coeFn_add (a • F) (Real.sqrt (1-a^2) • G), Lp.coeFn_smul a F,
    Lp.coeFn_smul (Real.sqrt (1-a^2)) G,
    Lp.coeFn_compMeasurePreserving (first D basis v)
      (measurePreserving_fst (μ := GaussianProductMix.law ι)
      (ν := GaussianProductMix.law ι)),
    Lp.coeFn_compMeasurePreserving (first D basis v)
      (measurePreserving_snd (μ := GaussianProductMix.law ι)
      (ν := GaussianProductMix.law ι))] with q hsum hF hG hfst hsnd
  change (a • F + Real.sqrt (1-a^2) • G) q = _
  simp only [hsum, Pi.add_apply, hF, hG, Pi.smul_apply, smul_eq_mul, F, G, hfst, hsnd,
    Function.comp_apply]

/-- Equality on the dense ORIGINAL basis proves the full mixing identity. -/
theorem mixed_eq_split (a : ℝ) (ha : |a| ≤ 1) :
    mixed D basis a ha = split D basis a := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr basis.dense_span)
  rintro _ ⟨i,rfl⟩
  apply Lp.ext
  have hm := (GaussianProductMix.measurePreserving_mix ι a ha).quasiMeasurePreserving.ae
    (first_basis D basis i)
  have hf := (measurePreserving_fst (μ := GaussianProductMix.law ι)
    (ν := GaussianProductMix.law ι)).quasiMeasurePreserving.ae (first_basis D basis i)
  have hs := (measurePreserving_snd (μ := GaussianProductMix.law ι)
    (ν := GaussianProductMix.law ι)).quasiMeasurePreserving.ae (first_basis D basis i)
  filter_upwards [mixed_ae D basis a ha (basis i), split_ae D basis a (basis i), hm,hf,hs]
    with q hleft hright hm hf hs
  rw [hleft,hright,hm,hf,hs]
  rfl

/-- Every original test satisfies the actual copied first-space mixing identity AE. -/
theorem first_mix (a : ℝ) (ha : |a| ≤ 1) (v : TemporalNoise.Space H) :
    (fun q ↦ first D basis v (GaussianProductMix.mix a q))
      =ᵐ[(GaussianProductMix.law ι).prod (GaussianProductMix.law ι)]
      (fun q ↦ a * first D basis v q.1 + Real.sqrt (1-a^2) * first D basis v q.2) := by
  have hm := mixed_ae D basis a ha v
  rw [mixed_eq_split] at hm
  exact hm.symm.trans (split_ae D basis a v)
end BCCK.GivenGaussianCoordinateFirst
