module

public import PAM.OrderedWienerFirst
public import PAM.PredictableLpDensity

/-!
# Deterministic interval density

The existing predictable density theorem, specialized to the trivial spatial
filtration, proves deterministic time density without a spatial separability
assumption.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.OrderedWienerDensity

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Deterministic interval rows, linear and continuous in the spatial Hilbert value. -/
def row (a b : ℝ≥0) :
    SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) →L[ℝ]
      OrderedWienerFirst.Domain G N :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
        (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) v
      map_add' := fun _ _ ↦ indicatorConstLp_add.symm
      map_smul' := fun c v ↦ by
        unfold indicatorConstLp
        rw [← MemLp.toLp_const_smul]
        congr 1
        funext t
        simp [Set.indicator_smul] }
    (HilbertStepEnergy.timeMeasure.real (Ioc a b) ^ (1 / (2 : ℝ≥0∞).toReal))
    (fun v ↦ by
      change ‖indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
        (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) v‖ ≤ _
      rw [mul_comm]
      exact norm_indicatorConstLp_le)

/-- The physical-coordinate intervals are particular deterministic rows. -/
theorem row_vector (a b : ℝ≥0) (y : V) :
    row G N a b (CoordinateNoiseIntegral.vector G N y) =
      OrderedWienerFirst.cutoff G N a b y := rfl

/-- The deterministic inclusion into ambient product L². -/
def ambient : OrderedWienerFirst.Domain G N →ₗᵢ[ℝ]
    Lp (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) 2
      (HilbertStepEnergy.timeMeasure.prod μ) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (by
    have := N.gaussian.isProbabilityMeasure
    exact measurePreserving_fst)

/-- The deterministic inclusion takes interval rows to product-rectangle indicators. -/
theorem ambient_row (a b : ℝ≥0)
    (v : SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
    (hs : MeasurableSet (Ioc a b ×ˢ (univ : Set Ω)))
    (hfin : (HilbertStepEnergy.timeMeasure.prod μ) (Ioc a b ×ˢ (univ : Set Ω)) ≠ ∞) :
    ambient G N (row G N a b v) = indicatorConstLp 2 hs hfin v := by
  have := N.gaussian.isProbabilityMeasure
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (row G N a b v) measurePreserving_fst,
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
      (show row G N a b v =ᵐ[HilbertStepEnergy.timeMeasure]
        (Ioc a b).indicator (fun _ ↦ v) from indicatorConstLp_coeFn
          (hs := measurableSet_Ioc (a := a) (b := b))
          (hμs := by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hfin) (c := v)]
      with p hp hrow hi
  change (Lp.compMeasurePreserving Prod.fst measurePreserving_fst (row G N a b v)) p = _
  rw [hp, hrow, hi]
  by_cases ht : p.1 ∈ Ioc a b <;> simp [ht]

/-- Every deterministic L² class belongs to any closed submodule containing
all bounded interval rows with arbitrary spatial values. -/
theorem mem_of_rows (S : Submodule ℝ (OrderedWienerFirst.Domain G N))
    (hS : IsClosed (S : Set (OrderedWienerFirst.Domain G N)))
    (hrow : ∀ a b v, row G N a b v ∈ S) (h : OrderedWienerFirst.Domain G N) : h ∈ S := by
  have := N.gaussian.isProbabilityMeasure
  let 𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω› := ⊥
  let A := S.map (ambient G N).toLinearMap
  have hA : IsClosed (A : Set (Lp (SpatialCovarianceHilbert.Hilbert
      (SpatialCovarianceHilbert.ofGraphNoise G N)) 2 (HilbertStepEnergy.timeMeasure.prod μ))) := by
    change IsClosed ((ambient G N) '' (S : Set _))
    exact (ambient G N).isometry.isClosedEmbedding.isClosedMap _ hS
  have hrect : ∀ s ∈ PredictableRectangles.rectangles 𝓕,
      ∀ (hs : MeasurableSet s)
        (hfin : (HilbertStepEnergy.timeMeasure.prod μ) s ≠ ∞), ∀ v,
      indicatorConstLp 2 hs hfin v ∈ A := by
    rintro s (⟨a, b, B, _, hB, rfl⟩ | ⟨B, _, rfl⟩) hs hfin v
    · rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl
      · simp
      · exact ⟨row G N a b v, hrow a b v, ambient_row G N a b v hs hfin⟩
    · have hz : indicatorConstLp 2 hs hfin v = 0 := by
        apply norm_eq_zero.mp
        rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real,
          HilbertStepLp.initial_slice_null]
        norm_num
      rw [hz]
      exact A.zero_mem
  have hh : AEStronglyMeasurable[𝓕.predictable] (ambient G N h)
      (HilbertStepEnergy.timeMeasure.prod μ) := by
    let hm := Lp.aestronglyMeasurable h
    refine ⟨hm.mk h ∘ Prod.fst,
      hm.stronglyMeasurable_mk.comp_measurable
        (OrderedWienerFirst.measurable_fst_predictable 𝓕), ?_⟩
    exact (Lp.coeFn_compMeasurePreserving h measurePreserving_fst).trans
      (measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hm.ae_eq_mk)
  obtain ⟨k, hk, hkh⟩ := PredictableLpDensity.mem_of_aestronglyMeasurable 𝓕 A hA hrect
    (ambient G N h) hh
  exact (ambient G N).injective hkh ▸ hk

/-- A finite physical coordinate has its original full-mass multiple of δ/mass. -/
theorem embed_single_eq_vector (y : V) (c : ℝ) :
    SpatialCovarianceHilbert.embed (SpatialCovarianceHilbert.ofGraphNoise G N)
      (SpatialCovarianceHilbert.single _ y c) =
      (c * G.mass y) • CoordinateNoiseIntegral.vector G N y := by
  rw [CoordinateNoiseIntegral.vector,
    SpatialCovarianceHilbert.embed_single_smul _ y c,
    SpatialCovarianceHilbert.embed_single_smul _ y (G.mass y)⁻¹, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ (show G.mass y ≠ 0 from ne_of_gt (G.mass_pos y)), mul_one]

/-- Closed-subspace density of the literal physical coordinate interval kernels. -/
theorem mem_of_cutoffs (S : Submodule ℝ (OrderedWienerFirst.Domain G N))
    (hS : IsClosed (S : Set (OrderedWienerFirst.Domain G N)))
    (hcut : ∀ a b y, OrderedWienerFirst.cutoff G N a b y ∈ S)
    (h : OrderedWienerFirst.Domain G N) : h ∈ S := by
  apply mem_of_rows G N S hS _ h
  intro a b v
  have hf (f : V →₀ ℝ) : row G N a b
      (SpatialCovarianceHilbert.embed (SpatialCovarianceHilbert.ofGraphNoise G N) f) ∈ S := by
    classical
    induction f using Finsupp.induction_linear with
    | zero =>
      change row G N a b (SpatialCovarianceHilbert.embed _ (0 : SpatialCovarianceHilbert.Finite _)) ∈ S
      simp
    | add f g hf hg =>
      have heq := congrArg (row G N a b)
        ((SpatialCovarianceHilbert.embed (SpatialCovarianceHilbert.ofGraphNoise G N)).map_add
          (f : SpatialCovarianceHilbert.Finite _) g)
      exact (heq.trans ((row G N a b).map_add _ _)).symm ▸ S.add_mem hf hg
    | single y c =>
      change row G N a b (SpatialCovarianceHilbert.embed _
        (SpatialCovarianceHilbert.single _ y c)) ∈ S
      rw [embed_single_eq_vector, map_smul, row_vector]
      exact S.smul_mem _ (hcut a b y)
  obtain ⟨f, hfseq⟩ := SpatialCovarianceHilbert.exists_finite_approximation
    (SpatialCovarianceHilbert.ofGraphNoise G N) v
  exact hS.mem_of_tendsto ((row G N a b).continuous.tendsto v |>.comp hfseq)
    (Filter.Eventually.of_forall (fun n ↦ hf (f n)))

end PAM.OrderedWienerDensity
