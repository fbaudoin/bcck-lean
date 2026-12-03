module
public import BCCK.ChronologicalPreimage
public import BCCK.PredictableIntegralNoise
public import BCCK.SourceWienerCentering
/-! # Every original predictable L² class has a genuine chronological expansion

The original Itô integral is centered and uses only original noise information.
Its genuine positive scalar Wiener expansion has actual chronological kernel
preimages with exact energy. The SAME original Itô isometry identifies the true
predictable sum with the original input. Actual closed divergence therefore
equals original Itô on EVERY original predictable L² class, without a chaos
representation or divergence-domain premise.
-/

@[expose] public section
open MeasureTheory
open scoped Topology NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.PredictableChronology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "K" => GivenChronologicalCreation.Kernel D basis

/-- Every original predictable class has a true square-summable chronological expansion. -/
theorem exists_expansion (u : GivenChronologicalCreation.Target D) :
    ∃ h : (n : ℕ) → K (n + 1), Summable (fun n ↦ ‖h n‖ ^ 2) ∧
      HasSum (fun n ↦ GivenChronologicalCreation.lift D basis n (h n)) u := by
  let F := GivenChronologicalCreation.integral D basis u
  have hm : F ∈ lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P := by
    rw [GivenNoiseSigma.noiseLpMeas_eq D basis]
    exact PredictableIntegralNoise.integral_mem D basis u
  obtain ⟨f, hf, _⟩ := SourceWienerCentering.existsUnique_positive D basis F
    (mem_lpMeas_iff_aestronglyMeasurable.mp hm)
  have hf' : HasSum (fun n ↦ HilbertWienerTransport.integral D basis (n + 1) (f n)) F := by
    simpa only [F, PredictableIntegralNoise.integral_mean_zero,
      map_zero, sub_zero] using hf
  let h : (n : ℕ) → K (n + 1) := fun n ↦ ChronologicalPreimage.kernel D basis n (f n)
  have he' := PAM.OrthogonalL2Series.hasSum_norm_sq
    (fun n ↦ HilbertWienerTransport.integral D basis (n + 1) (f n)) F hf'
    (fun m n hmn ↦ HilbertWienerTransport.inner_integral_of_ne D basis
      (m + 1) (n + 1) (fun he ↦ hmn (Nat.add_right_cancel he)) _ _)
  have he : Summable (fun n ↦ ‖h n‖ ^ 2) := by
    simpa only [h, ChronologicalPreimage.norm_kernel_sq,
      HilbertWienerTransport.norm_integral_sq] using he'.summable
  refine ⟨h, he, ?_⟩
  have hs := ChronologicalDivergenceSeries.summable_lift D basis h he
  have hi := (GivenChronologicalCreation.integral D basis).toContinuousLinearMap.hasSum hs.hasSum
  change HasSum (fun n ↦ GivenChronologicalCreation.integral D basis
    (GivenChronologicalCreation.lift D basis n (h n)))
    (GivenChronologicalCreation.integral D basis
      (∑' n, GivenChronologicalCreation.lift D basis n (h n))) at hi
  have hv (n : ℕ) : GivenChronologicalCreation.integral D basis
      (GivenChronologicalCreation.lift D basis n (h n)) =
        HilbertWienerTransport.integral D basis (n + 1) (f n) := by
    rw [← ChronologicalDivergenceSeries.output_val]
    exact ChronologicalPreimage.output_kernel D basis n (f n)
  have heq : GivenChronologicalCreation.integral D basis
      (∑' n, GivenChronologicalCreation.lift D basis n (h n)) = F := by
    exact (show HasSum (fun n ↦ HilbertWienerTransport.integral D basis (n + 1) (f n)) _ by
      simpa only [hv] using hi).unique hf'
  have hu := (GivenChronologicalCreation.integral D basis).injective heq
  simpa only [hu] using hs.hasSum

/-- EVERY original predictable L² class is in the actual divergence domain,
and its divergence is the SAME original Itô integral. -/
theorem divergence_eq_ito (u : GivenChronologicalCreation.Target D) :
    ∃ hu : ChronologicalDivergenceSeries.reading D u ∈
        (GaussianDivergence.divergence D basis).domain,
      (GaussianDivergence.divergence D basis
        ⟨ChronologicalDivergenceSeries.reading D u, hu⟩).val =
          GivenChronologicalCreation.integral D basis u := by
  obtain ⟨h, he, hs⟩ := exists_expansion D basis u
  have hd := ChronologicalDivergenceSeries.divergence_sum_eq_ito D basis h he
  simpa only [hs.tsum_eq] using hd

end BCCK.PredictableChronology
