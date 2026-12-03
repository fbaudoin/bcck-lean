module

public import PAM.CoordinateNoiseIntegral

/-!
# The deterministic first Wiener integral

The domain is the full deterministic time/spatial covariance Hilbert space,
not a supplied Gaussian map or a collection of Picard random variables.
The actual predictable integral constructs its linear isometry into scalar L².
Higher symmetric tensor powers and their normalization remain separate.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace PAM.OrderedWienerFirst

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The full deterministic time/spatial covariance Hilbert space. -/
abbrev Domain := Lp (SpatialCovarianceHilbert.Hilbert
  (SpatialCovarianceHilbert.ofGraphNoise G N)) 2 HilbertStepEnergy.timeMeasure

/-- Deterministic Borel time functions are predictable for the existing filtration. -/
theorem measurable_fst_predictable (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    @Measurable (ℝ≥0 × Ω) ℝ≥0 𝓕.predictable inferInstance Prod.fst := by
  apply measurable_of_Ioi
  intro t
  have heq : Prod.fst ⁻¹' Ioi t = Ioi t ×ˢ (univ : Set Ω) := by ext p; simp
  rw [heq]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

/-- The deterministic function embedded in ambient product L² is predictable. -/
theorem lift_mem (h : Domain G N) :
    Lp.compMeasurePreserving Prod.fst (by
      have := N.gaussian.isProbabilityMeasure
      exact measurePreserving_fst) h ∈
      lpMeas (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
        ℝ (SpatialNoiseFiltration.completedNatural N.W N.measurable μ).predictable
        2 (HilbertStepEnergy.timeMeasure.prod μ) := by
  have := N.gaussian.isProbabilityMeasure
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  let hm := Lp.aestronglyMeasurable h
  refine ⟨hm.mk h ∘ Prod.fst,
    hm.stronglyMeasurable_mk.comp_measurable (measurable_fst_predictable _), ?_⟩
  exact (Lp.coeFn_compMeasurePreserving h measurePreserving_fst).trans
    (measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hm.ae_eq_mk)

/-- Deterministic embedding with its norm inherited from the original full masses. -/
def lift : Domain G N →ₗᵢ[ℝ] ElementaryPredictableLp.Target G N where
  toFun h := ⟨Lp.compMeasurePreserving Prod.fst (by
    have := N.gaussian.isProbabilityMeasure
    exact measurePreserving_fst) h, lift_mem G N h⟩
  map_add' h k := Subtype.ext ((Lp.compMeasurePreserving _ _).map_add h k)
  map_smul' a h := Subtype.ext ((Lp.compMeasurePreservingₗ ℝ Prod.fst _).map_smul a h)
  norm_map' h := Lp.norm_compMeasurePreserving h _

/-- Its actual product-a.e. representative is independent of the random coordinate. -/
theorem lift_ae_eq (h : Domain G N) :
    (lift G N h).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] (fun p ↦ h p.1) :=
  Lp.coeFn_compMeasurePreserving h _

/-- The first Wiener integral is constructed from the completed actual Itô integral. -/
def integral : Domain G N →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (FullPredictableIntegral.integral G N).comp (lift G N)

/-- Exact first-order Wiener covariance; the factorial is `1! = 1`. -/
theorem inner_integral (h k : Domain G N) :
    inner ℝ (integral G N h) (integral G N k) = inner ℝ h k :=
  (integral G N).inner_map_map h k

/-- Exact first-order Wiener energy on the full deterministic covariance domain. -/
theorem norm_integral_sq (h : Domain G N) : ‖integral G N h‖ ^ 2 = ‖h‖ ^ 2 := by
  rw [(integral G N).norm_map]

/-- Every constructed first integral is centered. -/
theorem integral_mean_zero (h : Domain G N) :
    (∫ ω, integral G N h ω ∂μ) = 0 :=
  FullPredictableIntegral.integral_mean_zero G N (lift G N h)

/-- Null deterministic covariance classes give exactly zero stochastic L² class. -/
theorem integral_eq_zero_iff (h : Domain G N) : integral G N h = 0 ↔ h = 0 :=
  (integral G N).injective.eq_iff' (map_zero _)

/-- Deterministic time/physical-coordinate interval kernel, with original δ/mass. -/
def cutoff (a b : ℝ≥0) (y : V) : Domain G N :=
  indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (CoordinateNoiseIntegral.vector G N y)

omit [μ.IsComplete] in
/-- The deterministic coordinate interval has its literal Hilbert-valued representative. -/
theorem cutoff_ae_eq (a b : ℝ≥0) (y : V) :
    cutoff G N a b y =ᵐ[HilbertStepEnergy.timeMeasure]
      (Ioc a b).indicator (fun _ ↦ CoordinateNoiseIntegral.vector G N y) :=
  indicatorConstLp_coeFn

omit [μ.IsComplete] in
/-- Arbitrary deterministic coordinate intervals pair by their actual overlap. -/
theorem inner_cutoff (a b c d : ℝ≥0) (y z : V) :
    inner ℝ (cutoff G N a b y) (cutoff G N c d z) =
      HilbertStepEnergy.timeMeasure.real (Ioc a b ∩ Ioc c d) * N.covariance y z := by
  unfold cutoff
  rw [L2.inner_indicatorConstLp_indicatorConstLp _ _
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top),
    CoordinateNoiseIntegral.inner_vector_vector, smul_eq_mul]

omit [μ.IsComplete] in
/-- On one interval, the pairing has the original signed covariance and duration. -/
theorem inner_cutoff_same (a b : ℝ≥0) (hab : a ≤ b) (y z : V) :
    inner ℝ (cutoff G N a b y) (cutoff G N a b z) =
      ((b : ℝ) - a) * N.covariance y z := by
  rw [inner_cutoff, inter_self, HilbertStepEnergy.timeMeasure_real_Ioc a b hab]

omit [μ.IsComplete] in
/-- Chronologically disjoint physical coordinate kernels are orthogonal. -/
theorem inner_cutoff_of_separated (a b c d : ℝ≥0) (hbc : b ≤ c) (y z : V) :
    inner ℝ (cutoff G N a b y) (cutoff G N c d z) = 0 := by
  rw [inner_cutoff]
  have he : Ioc a b ∩ Ioc c d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact (not_lt_of_ge (ht.1.2.trans hbc)) ht.2.1
  rw [he, measureReal_empty, zero_mul]

/-- The predictable lift is the difference of the original coordinate cutoffs. -/
theorem lift_cutoff (a b : ℝ≥0) (hab : a ≤ b) (y : V) :
    lift G N (cutoff G N a b y) =
      CoordinateNoiseIntegral.cutoff G N b y - CoordinateNoiseIntegral.cutoff G N a y := by
  have := N.gaussian.isProbabilityMeasure
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [lift_ae_eq G N (cutoff G N a b y),
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (cutoff_ae_eq G N a b y),
    Lp.coeFn_sub (CoordinateNoiseIntegral.cutoff G N b y).val
      (CoordinateNoiseIntegral.cutoff G N a y).val,
    CoordinateNoiseIntegral.cutoff_ae_eq G N b y,
    CoordinateNoiseIntegral.cutoff_ae_eq G N a y] with p hp hc hs hpb hpa
  simp only [Function.comp_apply] at hc
  rw [hp, hc]
  change _ = ((CoordinateNoiseIntegral.cutoff G N b y).val -
    (CoordinateNoiseIntegral.cutoff G N a y).val) p
  rw [hs]
  simp only [Pi.sub_apply]
  rw [hpb, hpa]
  by_cases ht : p.1 ≤ a
  · have hnot : p.1 ∉ Ioc a b := fun h ↦ (not_lt_of_ge ht) h.1
    rw [indicator_of_notMem hnot]
    by_cases hzero : p.1 = 0
    · simp [hzero]
    · have hpos : 0 < p.1 := bot_lt_iff_ne_bot.mpr hzero
      simp [show p ∈ Ioc 0 b ×ˢ (univ : Set Ω) from ⟨⟨hpos, ht.trans hab⟩, mem_univ _⟩,
        show p ∈ Ioc 0 a ×ˢ (univ : Set Ω) from ⟨⟨hpos, ht⟩, mem_univ _⟩]
  · have hat : a < p.1 := lt_of_not_ge ht
    by_cases htb : p.1 ≤ b
    · simp [show p.1 ∈ Ioc a b from ⟨hat, htb⟩,
        show p ∈ Ioc 0 b ×ˢ (univ : Set Ω) from ⟨⟨lt_of_le_of_lt (bot_le : 0 ≤ a) hat, htb⟩, mem_univ _⟩,
        show p ∉ Ioc 0 a ×ˢ (univ : Set Ω) from fun h ↦ ht h.1.2]
    · simp [show p.1 ∉ Ioc a b from fun h ↦ htb h.2,
        show p ∉ Ioc 0 b ×ˢ (univ : Set Ω) from fun h ↦ htb h.1.2,
        show p ∉ Ioc 0 a ×ˢ (univ : Set Ω) from fun h ↦ ht h.1.2]

/-- The constructed first integral is the original coordinate-noise increment. -/
theorem integral_cutoff (a b : ℝ≥0) (hab : a ≤ b) (y : V) :
    integral G N (cutoff G N a b y) =
      CoordinateNoiseIntegral.noiseLp N b y - CoordinateNoiseIntegral.noiseLp N a y := by
  change FullPredictableIntegral.integral G N (lift G N (cutoff G N a b y)) = _
  rw [lift_cutoff G N a b hab, map_sub, CoordinateNoiseIntegral.integral_cutoff,
    CoordinateNoiseIntegral.integral_cutoff]

end PAM.OrderedWienerFirst
