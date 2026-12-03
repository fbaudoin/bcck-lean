module
public import BCCK.ChronologicalDivergence
public import PAM.OrthogonalHilbertSummability
public import PAM.OrthogonalL2Series

/-! # Genuine chronological chaos sums and original divergence–Itô equality

Square-summable original chronological kernels give actual predictable and
scalar chaos series. The proved closed divergence graph identifies their
true sums with the SAME original Itô integral; no summability or domain
conclusion is assumed in place of its coefficient energy.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped Topology ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ChronologicalDivergenceSeries
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "K" => GivenChronologicalCreation.Kernel D basis
local instance noise_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩
local instance predictable_fact : Fact (D.filtration.predictable ≤
    (inferInstance : MeasurableSpace (ℝ≥0 × Ω))) :=
  ⟨PAM.PredictableHilbertLp.predictable_le D.filtration⟩

/-- Actual original time/sample reading of any genuine original predictable L² class. -/
def reading : GivenChronologicalCreation.Target D →ₗᵢ[ℝ] Lp T 2 P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (OriginalTemporalFubini.equivalence (H := H) P).toLinearIsometry.comp
    (GivenChronologicalCreation.Target D).subtypeₗᵢ

/-- Every actual chronological temporal field is the reading of its actual predictable lift. -/
theorem field_eq_reading (n : ℕ) (h : K (n + 1)) :
    ChronologicalTemporalField.field D basis n h =
      reading D (GivenChronologicalCreation.lift D basis n h) := rfl

/-- Original next-chaos creation has the SAME actual original predictable Itô value. -/
theorem output_val (n : ℕ) (h : K (n + 1)) :
    (ChronologicalDivergence.output D basis n h).val =
      GivenChronologicalCreation.integral D basis (GivenChronologicalCreation.lift D basis n h) :=
  (GivenChronologicalCreation.integral_lift_multiple D basis n h).symm

/-- The true original Itô isometry transfers actual scalar cross-chaos orthogonality to lifts. -/
theorem inner_lift_of_ne (m n : ℕ) (hmn : m ≠ n) (h : K (m + 1)) (g : K (n + 1)) :
    inner ℝ (GivenChronologicalCreation.lift D basis m h)
      (GivenChronologicalCreation.lift D basis n g) = 0 := by
  calc
    _ = inner ℝ (GivenChronologicalCreation.integral D basis
        (GivenChronologicalCreation.lift D basis m h))
        (GivenChronologicalCreation.integral D basis
          (GivenChronologicalCreation.lift D basis n g)) :=
      ((GivenChronologicalCreation.integral D basis).inner_map_map _ _).symm
    _ = 0 := by
      rw [GivenChronologicalCreation.integral_lift_multiple,
        GivenChronologicalCreation.integral_lift_multiple]
      exact MultipleWienerIntegral.inner_integral_of_ne D basis (m + 1) (n + 1)
        (fun he ↦ hmn (Nat.add_right_cancel he)) h.val g.val

/-- Actual original scalar creations of distinct chronological orders are orthogonal. -/
theorem inner_output_of_ne (m n : ℕ) (hmn : m ≠ n) (h : K (m + 1)) (g : K (n + 1)) :
    inner ℝ (ChronologicalDivergence.output D basis m h)
      (ChronologicalDivergence.output D basis n g) = 0 := by
  change inner ℝ (ChronologicalDivergence.output D basis m h).val
    (ChronologicalDivergence.output D basis n g).val = 0
  rw [output_val, output_val, (GivenChronologicalCreation.integral D basis).inner_map_map]
  exact inner_lift_of_ne D basis m n hmn h g

/-- Every genuine chronological creation has its exact original kernel norm. -/
theorem norm_output (n : ℕ) (h : K (n + 1)) :
    ‖ChronologicalDivergence.output D basis n h‖ = ‖h‖ := by
  change ‖(ChronologicalDivergence.output D basis n h).val‖ = _
  rw [output_val, (GivenChronologicalCreation.integral D basis).norm_map,
    (GivenChronologicalCreation.lift D basis n).norm_map]

/-- Actual chronological kernel energy constructs the true ORIGINAL predictable sum. -/
theorem summable_lift (h : (n : ℕ) → K (n + 1)) (he : Summable (fun n ↦ ‖h n‖ ^ 2)) :
    Summable (fun n ↦ GivenChronologicalCreation.lift D basis n (h n)) := by
  apply PAM.OrthogonalHilbertSeries.summable
  · intro m n hmn
    exact inner_lift_of_ne D basis m n hmn _ _
  · simpa only [(GivenChronologicalCreation.lift D basis _).norm_map] using he

/-- Actual chronological kernel energy constructs the true original scalar creation sum. -/
theorem summable_output (h : (n : ℕ) → K (n + 1)) (he : Summable (fun n ↦ ‖h n‖ ^ 2)) :
    Summable (fun n ↦ ChronologicalDivergence.output D basis n (h n)) := by
  apply PAM.OrthogonalHilbertSeries.summable
  · intro m n hmn
    exact inner_output_of_ne D basis m n hmn _ _
  · simpa only [norm_output] using he

/-- The true original temporal sum is the genuine reading of the true predictable sum. -/
theorem hasSum_field (h : (n : ℕ) → K (n + 1)) (he : Summable (fun n ↦ ‖h n‖ ^ 2)) :
    HasSum (fun n ↦ ChronologicalTemporalField.field D basis n (h n))
      (reading D (∑' n, GivenChronologicalCreation.lift D basis n (h n))) := by
  have hs := (reading D).toContinuousLinearMap.hasSum (summable_lift D basis h he).hasSum
  change HasSum (fun n ↦ reading D (GivenChronologicalCreation.lift D basis n (h n)))
    (reading D (∑' n, GivenChronologicalCreation.lift D basis n (h n))) at hs
  simpa only [field_eq_reading] using hs

/-- The genuine original predictable sum has EXACT original chronological coefficient energy. -/
theorem hasSum_energy (h : (n : ℕ) → K (n + 1)) (he : Summable (fun n ↦ ‖h n‖ ^ 2)) :
    HasSum (fun n ↦ ‖h n‖ ^ 2)
      (‖∑' n, GivenChronologicalCreation.lift D basis n (h n)‖ ^ 2) := by
  have hi := (GivenChronologicalCreation.integral D basis).toContinuousLinearMap.hasSum
    (summable_lift D basis h he).hasSum
  have hh := PAM.OrthogonalL2Series.hasSum_norm_sq
    (fun n ↦ GivenChronologicalCreation.integral D basis
      (GivenChronologicalCreation.lift D basis n (h n)))
    (GivenChronologicalCreation.integral D basis
      (∑' n, GivenChronologicalCreation.lift D basis n (h n))) hi
    (fun m n hmn ↦ by
      rw [(GivenChronologicalCreation.integral D basis).inner_map_map]
      exact inner_lift_of_ne D basis m n hmn _ _)
  simpa only [(GivenChronologicalCreation.integral D basis).norm_map,
    (GivenChronologicalCreation.lift D basis _).norm_map] using hh

/-- Genuine original chronological input/output sums belong to the ACTUAL
closed divergence graph. -/
theorem mem_graph_sum (h : (n : ℕ) → K (n + 1)) (he : Summable (fun n ↦ ‖h n‖ ^ 2)) :
    (reading D (∑' n, GivenChronologicalCreation.lift D basis n (h n)),
      ∑' n, ChronologicalDivergence.output D basis n (h n)) ∈
        (GaussianDivergence.divergence D basis).graph := by
  classical
  have hf := hasSum_field D basis h he
  have ho := (summable_output D basis h he).hasSum
  have hs (s : Finset ℕ) :
      (∑ n ∈ s, ChronologicalTemporalField.field D basis n (h n),
        ∑ n ∈ s, ChronologicalDivergence.output D basis n (h n)) ∈
          (GaussianDivergence.divergence D basis).graph := by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty, Prod.zero_eq_mk] using
        (GaussianDivergence.divergence D basis).graph.zero_mem
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, Prod.mk_add_mk] using
        (GaussianDivergence.divergence D basis).graph.add_mem
          (ChronologicalDivergence.mem_graph D basis a (h a)) ih
  exact (GaussianDivergence.divergence_isClosed D basis).mem_of_tendsto
    (hf.prodMk_nhds ho) (Filter.Eventually.of_forall hs)

/-- Actual divergence EQUALS original Itô on EVERY constructed square-summable chronological sum. -/
theorem divergence_sum_eq_ito (h : (n : ℕ) → K (n + 1))
    (he : Summable (fun n ↦ ‖h n‖ ^ 2)) :
    ∃ hu : reading D (∑' n, GivenChronologicalCreation.lift D basis n (h n)) ∈
        (GaussianDivergence.divergence D basis).domain,
      (GaussianDivergence.divergence D basis
        ⟨reading D (∑' n, GivenChronologicalCreation.lift D basis n (h n)), hu⟩).val =
          GivenChronologicalCreation.integral D basis
            (∑' n, GivenChronologicalCreation.lift D basis n (h n)) := by
  have hm := mem_graph_sum D basis h he
  have hu := LinearPMap.mem_domain_of_mem_graph hm
  have hd := (GaussianDivergence.divergence D basis).mem_graph_snd_inj
    ((GaussianDivergence.divergence D basis).mem_graph ⟨_, hu⟩) hm rfl
  have ho := (NoiseL2 D).subtypeL.hasSum (summable_output D basis h he).hasSum
  change HasSum (fun n ↦ (ChronologicalDivergence.output D basis n (h n)).val)
    (∑' n, ChronologicalDivergence.output D basis n (h n)).val at ho
  have hi := (GivenChronologicalCreation.integral D basis).toContinuousLinearMap.hasSum
    (summable_lift D basis h he).hasSum
  have hv := (show HasSum (fun n ↦ GivenChronologicalCreation.integral D basis
      (GivenChronologicalCreation.lift D basis n (h n)))
        (∑' n, ChronologicalDivergence.output D basis n (h n)).val by
    simpa only [output_val] using ho).unique hi
  exact ⟨hu, (congrArg Subtype.val hd).trans hv⟩

end BCCK.ChronologicalDivergenceSeries
