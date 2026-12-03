module
public import BCCK.WienerDivergenceRowEnergy
public import PAM.OrthogonalHilbertSummability
public import PAM.OrthogonalL2Series

/-! # Genuine infinite original chaos-row divergence

Actual original homogeneous fields and scalar creations are orthogonal.
Their literal factorial energies construct convergent series, and the PROVED
closed divergence graph identifies their actual sums. No divergence-domain or
stochastic intertwining conclusion is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology
noncomputable section
namespace BCCK.WienerDivergenceSeries
open PAM.OrderedWienerTensor FiniteWienerPolynomials WienerDivergenceRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- The exact original row-factorial energy gives actual vector-valued field summability. -/
theorem summable_field (c : (n : ℕ) → Rows (H := H) n)
    (hc : Summable (fun n ↦ (n.factorial : ℝ) * ‖c n‖ ^ 2)) :
    Summable (fun n ↦ field D basis n (c n)) := by
  apply PAM.OrthogonalHilbertSeries.summable
  · intro m n hmn
    exact WienerDivergenceRowEnergy.inner_field_of_ne D basis m n hmn _ _
  · simpa only [WienerDivergenceRowEnergy.norm_field_sq] using hc

/-- Literal FULL-symmetrized creation energy gives actual original all-W scalar summability. -/
theorem summable_output (c : (n : ℕ) → Rows (H := H) n)
    (hc : Summable (fun n ↦ ((n + 1).factorial : ℝ) *
      ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))‖ ^ 2)) :
    Summable (fun n ↦ output D basis n (c n)) := by
  apply PAM.OrthogonalHilbertSeries.summable
  · intro m n hmn
    exact WienerDivergenceRowEnergy.inner_output_of_ne D basis m n hmn _ _
  · simpa only [WienerDivergenceRowEnergy.norm_output_sq] using hc

/-- Genuine factorial energies put the ACTUAL two original sums in the actual closed divergence graph. -/
theorem mem_graph (c : (n : ℕ) → Rows (H := H) n)
    (hf : Summable (fun n ↦ (n.factorial : ℝ) * ‖c n‖ ^ 2))
    (ho : Summable (fun n ↦ ((n + 1).factorial : ℝ) *
      ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))‖ ^ 2)) :
    (∑' n, field D basis n (c n), ∑' n, output D basis n (c n)) ∈
      (GaussianDivergence.divergence D basis).graph := by
  classical
  have hfs := (summable_field D basis c hf).hasSum
  have hos := (summable_output D basis c ho).hasSum
  have hs (s : Finset ℕ) :
      (∑ n ∈ s, field D basis n (c n), ∑ n ∈ s, output D basis n (c n)) ∈
        (GaussianDivergence.divergence D basis).graph := by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty, Prod.zero_eq_mk] using
        (GaussianDivergence.divergence D basis).graph.zero_mem
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, Prod.mk_add_mk] using
        (GaussianDivergence.divergence D basis).graph.add_mem
          (WienerDivergenceRows.mem_graph D basis a (c a)) ih
  exact (GaussianDivergence.divergence_isClosed D basis).mem_of_tendsto
    (hfs.prodMk_nhds hos) (Eventually.of_forall hs)

/-- ACTUAL divergence-domain membership and next-chaos sum, for all represented original row series. -/
theorem divergence_sum (c : (n : ℕ) → Rows (H := H) n)
    (hf : Summable (fun n ↦ (n.factorial : ℝ) * ‖c n‖ ^ 2))
    (ho : Summable (fun n ↦ ((n + 1).factorial : ℝ) *
      ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))‖ ^ 2)) :
    ∃ hu : (∑' n, field D basis n (c n)) ∈ (GaussianDivergence.divergence D basis).domain,
      GaussianDivergence.divergence D basis ⟨∑' n, field D basis n (c n), hu⟩ =
        ∑' n, output D basis n (c n) := by
  have hm := mem_graph D basis c hf ho
  have hu := LinearPMap.mem_domain_of_mem_graph hm
  refine ⟨hu, ?_⟩
  exact (GaussianDivergence.divergence D basis).mem_graph_snd_inj
    ((GaussianDivergence.divergence D basis).mem_graph ⟨_, hu⟩) hm rfl

/-- The ACTUAL scalar creation series has its exact original projected-factorial energy. -/
theorem hasSum_output_energy (c : (n : ℕ) → Rows (H := H) n)
    (ho : Summable (fun n ↦ ((n + 1).factorial : ℝ) *
      ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))‖ ^ 2)) :
    HasSum (fun n ↦ ((n + 1).factorial : ℝ) *
      ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))‖ ^ 2)
      (‖∑' n, output D basis n (c n)‖ ^ 2) := by
  have hs := (summable_output D basis c ho).hasSum
  have ha := (NoiseL2 D).subtypeL.hasSum hs
  have h := PAM.OrthogonalL2Series.hasSum_norm_sq (fun n ↦ (output D basis n (c n)).val)
    (∑' n, output D basis n (c n)).val ha
    (fun m n hmn ↦ WienerDivergenceRowEnergy.inner_output_of_ne D basis m n hmn _ _)
  change HasSum (fun n ↦ ‖output D basis n (c n)‖ ^ 2)
    (‖∑' n, output D basis n (c n)‖ ^ 2) at h
  simpa only [WienerDivergenceRowEnergy.norm_output_sq] using h

end BCCK.WienerDivergenceSeries
