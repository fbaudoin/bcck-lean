module
public import BCCK.ChronologicalTemporalField
public import BCCK.WienerCreationSymmetry

/-! # Actual divergence equals original Itô integration on completed chronological rows

The genuine original temporal-field realization, actual finite-chaos creation
and literal full tensor symmetry prove the graph identity on original rectangles.
Original chronological completion density and the proved closed divergence graph
extend it to EVERY completed chronological row, without a domain premise.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ChronologicalDivergence
open FiniteWienerPolynomials PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H

/-- Actual original next-order scalar creation of a completed chronological kernel. -/
def output (n : ℕ) : GivenChronologicalCreation.Kernel D basis (n + 1) →L[ℝ] NoiseL2 D :=
  (gradeIntegral D basis (n + 1)).comp
    ((HilbertSymmetrization.projection T (n + 1)).comp
      (GivenChronologicalCreation.Kernel D basis (n + 1)).subtypeL)

/-- Literal last-slot symmetrization gives the actual completed original rectangle creation. -/
theorem output_rectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    output D basis n (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r) =
      WienerDivergenceCreation.creation D basis n
        (ElementaryTemporalIntegral.interval (r.left n) (r.right n) (r.site n))
        (HilbertSymmetrization.projection T n (GivenChronologicalCreation.rectangle n r)) := by
  change gradeIntegral D basis (n + 1)
    (HilbertSymmetrization.projection T (n + 1)
      (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r).val) = _
  rw [GivenChronologicalCreation.kernelRectangle_val]
  let g := fun i : Fin n ↦
    ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i)
  let h := ElementaryTemporalIntegral.interval (r.left n) (r.right n) (r.site n)
  have he := WienerCreationSymmetry.projection_prepend_snoc (H := H) n h g
  have hv : Fin.snoc g h = (fun i : Fin (n + 1) ↦
      ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i)) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      rfl
    · simp only [Fin.snoc_castSucc]
      rfl
  rw [hv] at he
  exact congrArg (gradeIntegral D basis (n + 1)) he.symm

/-- Every original chronological rectangle lies in the ACTUAL divergence graph. -/
theorem mem_graph_rectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    (ChronologicalTemporalField.field D basis n
      (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r),
      output D basis n (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r)) ∈
        (GaussianDivergence.divergence D basis).graph := by
  rw [ChronologicalTemporalField.field_rectangle, output_rectangle]
  obtain ⟨hu, hv⟩ := WienerDivergenceCreation.divergence_row D basis n
    (ElementaryTemporalIntegral.interval (r.left n) (r.right n) (r.site n))
    (HilbertSymmetrization.projection T n (GivenChronologicalCreation.rectangle n r))
  exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨_, hu⟩, rfl, hv⟩

/-- Original completion density and closedness prove the graph identity for EVERY row. -/
theorem mem_graph (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :
    (ChronologicalTemporalField.field D basis n h, output D basis n h) ∈
      (GaussianDivergence.divergence D basis).graph := by
  classical
  let M := (GaussianDivergence.divergence D basis).graph.comap
    ((ChronologicalTemporalField.field D basis n).toContinuousLinearMap.prod
      (output D basis n)).toLinearMap
  have hM : IsClosed (M : Set (GivenChronologicalCreation.Kernel D basis (n + 1))) :=
    (GaussianDivergence.divergence_isClosed D basis).preimage
      (((ChronologicalTemporalField.field D basis n).continuous).prodMk
        (output D basis n).continuous)
  change h ∈ M
  obtain ⟨k, rfl⟩ := (GivenChronologicalCreation.kernelEquivalence D basis (n + 1)).surjective h
  refine Completion.induction_on k
    (hM.preimage (GivenChronologicalCreation.kernelEquivalence D basis (n + 1)).continuous) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  let c₀ : PAM.OrderedWienerCompletion.Rectangle H →₀ ℝ := c
  have he : GivenChronologicalCreation.kernelEquivalence D basis (n + 1)
      ((SeparationQuotient.mk c : PAM.OrderedWienerCompletion.NullQuotient
        HilbertNoisePresentation.unitMass D.indexedNoise (n + 1)) :
          PAM.OrderedWienerCompletion.Domain
            HilbertNoisePresentation.unitMass D.indexedNoise (n + 1)) =
      ∑ r ∈ c₀.support, c₀ r • GivenChronologicalCreation.kernelRectangle D basis (n + 1) r := by
    apply Subtype.ext
    change GivenChronologicalCreation.tensor D basis (n + 1) _ = _
    rw [GivenChronologicalCreation.tensor_mk]
    simp only [GivenChronologicalCreation.raw, Finsupp.linearCombination_apply, Finsupp.sum,
      Submodule.coe_sum, Submodule.coe_smul, GivenChronologicalCreation.kernelRectangle_val, c₀]
  rw [he]
  apply M.sum_mem
  intro r hr
  exact M.smul_mem (c₀ r) (mem_graph_rectangle D basis n r)

/-- EVERY actual original completed chronological row belongs to the genuine divergence domain. -/
theorem mem_domain (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :
    ChronologicalTemporalField.field D basis n h ∈ (GaussianDivergence.divergence D basis).domain :=
  LinearPMap.mem_domain_of_mem_graph (mem_graph D basis n h)

/-- Actual original divergence is the literal next-order original multiple integral. -/
theorem divergence_eq_multiple (n : ℕ)
    (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :
    (GaussianDivergence.divergence D basis
      ⟨ChronologicalTemporalField.field D basis n h, mem_domain D basis n h⟩).val =
        MultipleWienerIntegral.integral D basis (n + 1) h.val := by
  have he := (GaussianDivergence.divergence D basis).mem_graph_snd_inj
    ((GaussianDivergence.divergence D basis).mem_graph
      ⟨ChronologicalTemporalField.field D basis n h, mem_domain D basis n h⟩)
    (mem_graph D basis n h) rfl
  exact congrArg Subtype.val he

/-- Actual divergence EQUALS the SAME original predictable Itô integral on EVERY completed row. -/
theorem divergence_eq_ito (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :
    (GaussianDivergence.divergence D basis
      ⟨ChronologicalTemporalField.field D basis n h, mem_domain D basis n h⟩).val =
        GivenChronologicalCreation.integral D basis (GivenChronologicalCreation.lift D basis n h) :=
  (divergence_eq_multiple D basis n h).trans
    (GivenChronologicalCreation.integral_lift_multiple D basis n h).symm

/-- The actual chronological divergence retains the exact original Itô isometry. -/
theorem norm_divergence (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :
    ‖GaussianDivergence.divergence D basis
      ⟨ChronologicalTemporalField.field D basis n h, mem_domain D basis n h⟩‖ = ‖h‖ := by
  change ‖(GaussianDivergence.divergence D basis
    ⟨ChronologicalTemporalField.field D basis n h, mem_domain D basis n h⟩).val‖ = _
  rw [divergence_eq_ito, (GivenChronologicalCreation.integral D basis).norm_map,
    (GivenChronologicalCreation.lift D basis n).norm_map]

end BCCK.ChronologicalDivergence
