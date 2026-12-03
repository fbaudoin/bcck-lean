module
public import BCCK.RawCylinderCore
public import BCCK.PredictableChronology

/-! # Literal conventional-cylinder characterization of original divergence

The genuine closure of the RAW conventional cylinder graph extends its actual
continuous pairings to the full closed derivative. Thus tests against every
literal conventional cylinder characterize the true original adjoint graph,
domain and value. Original predictable Itô integration satisfies these tests
and is the unique cylinder-defined divergence on the SAME original Ω/P.

The class is the explicit Nualart companion Definition 5.1 class. No ambient
noise completeness, replacement law, target duality or span proxy is assumed.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.CylinderSkorohod
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "𝓣" => TemporalNoise.Space H
local notation "V" => Lp 𝓣 2 P
local notation "DG" => GaussianDivergence.closedGradient D basis
local notation "δ" => GaussianDivergence.divergence D basis
local instance noise_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- Literal original duality against every all-orders smooth cylinder and its derivative. -/
def Tests (u : V) (Z : NoiseL2 D) : Prop :=
  ∀ q ∈ ConventionalCylinderCore.pairs D, inner ℝ Z q.1 = inner ℝ u q.2

/-- Actual raw-cylinder closure extends the genuine continuous duality, with no new core premise. -/
theorem closed_duality (u : V) (Z : NoiseL2 D) (ht : Tests D u Z) (F : (DG).domain) :
    inner ℝ Z (F : NoiseL2 D) = inner ℝ u ((DG) F) := by
  have hc : IsClosed {q : NoiseL2 D × V | inner ℝ Z q.1 = inner ℝ u q.2} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have hall := closure_minimal ht hc
  have hF : ((F : NoiseL2 D), (DG) F) ∈ closure (ConventionalCylinderCore.pairs D) := by
    rw [RawCylinderCore.closure_pairs D basis]
    exact (DG).mem_graph F
  exact hall hF

/-- EVERY literal conventional cylinder test is equivalent to the ACTUAL original adjoint graph. -/
theorem graph_iff_tests (u : V) (Z : NoiseL2 D) :
    (∃ hu : u ∈ (δ).domain, (δ) ⟨u,hu⟩ = Z) ↔ Tests D u Z := by
  constructor
  · rintro ⟨hu,rfl⟩ q hq
    obtain ⟨F,hF,hG⟩ := (LinearPMap.mem_graph_iff _).mp
      (ConventionalCylinderCore.pairs_subset D basis hq)
    have he := GaussianDivergence.duality D basis ⟨u,hu⟩ F
    rw [hF,hG] at he
    exact he
  · intro ht
    have hall := closed_duality D basis u Z ht
    have hu := LinearPMap.mem_adjoint_domain_of_exists (T := DG) u ⟨Z,hall⟩
    exact ⟨hu, LinearPMap.adjoint_apply_eq
      (GaussianDivergence.dense_domain D basis) ⟨u,hu⟩ hall⟩

/-- Original divergence-domain membership equals existence of its literal cylinder dual value. -/
theorem domain_iff_exists_tests (u : V) :
    u ∈ (δ).domain ↔ ∃ Z : NoiseL2 D, Tests D u Z := by
  constructor
  · intro hu
    exact ⟨(δ) ⟨u,hu⟩, (graph_iff_tests D basis u _).mp ⟨hu,rfl⟩⟩
  · rintro ⟨Z,ht⟩
    exact ((graph_iff_tests D basis u Z).mpr ht).choose

include basis in
/-- Literal smooth-cylinder duality determines its original noise-measurable value uniquely. -/
theorem unique_value (u : V) (Z Z' : NoiseL2 D)
    (ht : Tests D u Z) (ht' : Tests D u Z') : Z = Z' := by
  obtain ⟨hu,he⟩ := (graph_iff_tests D basis u Z).mpr ht
  obtain ⟨hu',he'⟩ := (graph_iff_tests D basis u Z').mpr ht'
  exact he.symm.trans he'

/-- The traditional smooth-cylinder bounded-duality criterion gives the SAME actual domain. -/
theorem domain_iff_bound (u : V) : u ∈ (δ).domain ↔
    ∃ C : ℝ, ∀ q ∈ ConventionalCylinderCore.pairs D,
      |inner ℝ u q.2| ≤ C * ‖q.1‖ := by
  constructor
  · intro hu
    let Z := (δ) ⟨u,hu⟩
    have ht := (graph_iff_tests D basis u Z).mp ⟨hu,rfl⟩
    refine ⟨‖Z‖, fun q hq ↦ ?_⟩
    rw [← ht q hq]
    exact abs_real_inner_le_norm _ _
  · rintro ⟨C,hC⟩
    have hc : IsClosed {q : NoiseL2 D × V | |inner ℝ u q.2| ≤ C * ‖q.1‖} :=
      isClosed_le (continuous_const.inner continuous_snd).abs
        (continuous_const.mul continuous_fst.norm)
    have hs : ConventionalCylinderCore.pairs D ⊆
        {q : NoiseL2 D × V | |inner ℝ u q.2| ≤ C * ‖q.1‖} := fun q hq ↦ hC q hq
    have hall := closure_minimal hs hc
    have hb (F : (DG).domain) : |inner ℝ u ((DG) F)| ≤ C * ‖(F : NoiseL2 D)‖ := by
      exact hall (show ((F : NoiseL2 D), (DG) F) ∈
          closure (ConventionalCylinderCore.pairs D) by
        rw [RawCylinderCore.closure_pairs D basis]
        exact (DG).mem_graph F)
    let L : (DG).domain →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap.comp (DG).toFun
    rw [GaussianDivergence.divergence, LinearPMap.mem_adjoint_domain_iff]
    have hbound : ∀ F : (DG).domain, ‖L F‖ ≤ C * ‖F‖ := by
      intro F
      change ‖inner ℝ u ((DG) F)‖ ≤ C * ‖(F : NoiseL2 D)‖
      rw [Real.norm_eq_abs]
      exact hb F
    have hL : Continuous L := AddMonoidHomClass.continuous_of_bound L C hbound
    exact hL

/-- The actual original Itô value belongs to original noise information. -/
def itoValue (u : GivenChronologicalCreation.Target D) : NoiseL2 D := by
  refine ⟨GivenChronologicalCreation.integral D basis u, ?_⟩
  change _ ∈ lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P
  rw [GivenNoiseSigma.noiseLpMeas_eq D basis]
  exact PredictableIntegralNoise.integral_mem D basis u

/-- EVERY original predictable L² class satisfies genuine literal smooth-cylinder duality
with its SAME original Itô integral. -/
theorem predictable_tests (u : GivenChronologicalCreation.Target D) :
    Tests D (ChronologicalDivergenceSeries.reading D u) (itoValue D basis u) := by
  apply (graph_iff_tests D basis _ _).mp
  obtain ⟨hu,he⟩ := PredictableChronology.divergence_eq_ito D basis u
  exact ⟨hu,Subtype.ext he⟩

include basis in
/-- EVERY original predictable field has a UNIQUE original literal-cylinder divergence value,
and that value is its SAME original Itô integral. -/
theorem predictable_existsUnique (u : GivenChronologicalCreation.Target D) :
    ∃! Z : NoiseL2 D, Tests D (ChronologicalDivergenceSeries.reading D u) Z := by
  refine ⟨itoValue D basis u, predictable_tests D basis u, fun Z hZ ↦ ?_⟩
  exact unique_value D basis _ Z _ hZ (predictable_tests D basis u)

/-- Any value defined by the literal source cylinder tests equals the actual original Itô value. -/
theorem predictable_value_eq_ito (u : GivenChronologicalCreation.Target D) (Z : NoiseL2 D)
    (ht : Tests D (ChronologicalDivergenceSeries.reading D u) Z) :
    Z.val = GivenChronologicalCreation.integral D basis u :=
  congrArg Subtype.val (unique_value D basis _ Z _ ht (predictable_tests D basis u))

/-- Literal cylinder-defined divergence on EVERY original predictable class has actual
adjoint-domain membership, with the SAME original integral as its value. -/
theorem predictable_mem_domain (u : GivenChronologicalCreation.Target D) :
    ∃ hu : ChronologicalDivergenceSeries.reading D u ∈ (δ).domain,
      (δ) ⟨ChronologicalDivergenceSeries.reading D u,hu⟩ = itoValue D basis u :=
  (graph_iff_tests D basis _ _).mpr (predictable_tests D basis u)

end BCCK.CylinderSkorohod
