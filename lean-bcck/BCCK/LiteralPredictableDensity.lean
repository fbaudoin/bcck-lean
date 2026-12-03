module
public import BCCK.FinitePredictableGrid
public import PAM.PredictableLpDensity
public import Mathlib.Topology.Sequences

/-! # Dense literal finite bounded rectangles in the actual predictable product L² -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.LiteralPredictableDensity

open PAM.HilbertStepEnergy (timeMeasure)
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]

structure Atom where
  left : ℝ≥0
  right : ℝ≥0
  event : Set Ω
  measurable_event : MeasurableSet[ℱ left] event
  direction : E

abbrev Raw := Atom (E := E) ℱ →₀ ℝ

abbrev box (A : Atom (E := E) ℱ) : Set (ℝ≥0 × Ω) :=
  Ioc A.left A.right ×ˢ A.event

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem box_measurable (A : Atom (E := E) ℱ) : MeasurableSet (box ℱ A) :=
  measurableSet_Ioc.prod (ℱ.le _ _ A.measurable_event)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem box_ne_top (A : Atom (E := E) ℱ) : (timeMeasure.prod P) (box ℱ A) ≠ ⊤ := by
  rw [box,Measure.prod_prod, PAM.HilbertStepEnergy.timeMeasure_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

def atomClass (A : Atom (E := E) ℱ) : Lp E 2 (timeMeasure.prod P) :=
  indicatorConstLp 2 (box_measurable ℱ A) (box_ne_top ℱ P A) A.direction

def evaluate : Raw (E := E) ℱ →ₗ[ℝ] Lp E 2 (timeMeasure.prod P) :=
  Finsupp.linearCombination ℝ (atomClass ℱ P)

theorem mem_closure (f : Lp E 2 (timeMeasure.prod P))
    (hf : AEStronglyMeasurable[ℱ.predictable] f (timeMeasure.prod P)) :
    f ∈ closure (Set.range (evaluate (E := E) ℱ P)) := by
  let S := (evaluate (E := E) ℱ P).range.topologicalClosure
  change f ∈ S
  apply PAM.PredictableLpDensity.mem_of_aestronglyMeasurable ℱ S (Submodule.isClosed_topologicalClosure _) _ f hf
  intro s hs hsm hfin c
  rcases hs with ⟨a,b,A,hab,hA,rfl⟩ | ⟨A,hA,rfl⟩
  · let atom : Atom (E := E) ℱ := ⟨a,b,A,hA,c⟩
    apply Submodule.le_topologicalClosure
    refine ⟨Finsupp.single atom 1, ?_⟩
    simp only [evaluate,Finsupp.linearCombination_single,one_smul]
    rfl
  · have hzero : indicatorConstLp 2 hsm hfin c = 0 := by
      apply norm_eq_zero.mp
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real,
        PAM.HilbertStepLp.initial_slice_null]
      simp
    rw [hzero]
    exact S.zero_mem

/-- The actual dense class is the explicit original finite predictable field. -/
theorem evaluate_ae (r : Raw (E := E) ℱ) :
    (evaluate ℱ P r : ℝ≥0 × Ω → E) =ᵐ[timeMeasure.prod P]
      (fun q ↦ FinitePredictableGrid.field
        (fun i : r.support ↦ i.1.left) (fun i : r.support ↦ i.1.right)
        (fun i : r.support ↦ i.1.event) (fun i : r.support ↦ r i.1 • i.1.direction) q.1 q.2) := by
  classical
  simp only [evaluate,Finsupp.linearCombination_apply,Finsupp.sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h : ∀ A ∈ r.support,
      ((r A • atomClass ℱ P A : Lp E 2 (timeMeasure.prod P)) : ℝ≥0 × Ω → E)
        =ᵐ[timeMeasure.prod P] (fun q ↦ if q.1 ∈ Ioc A.left A.right ∧ q.2 ∈ A.event
          then r A • A.direction else 0) := by
    intro A _
    refine (Lp.coeFn_smul (r A) (atomClass ℱ P A)).trans ?_
    have he : (atomClass ℱ P A : ℝ≥0 × Ω → E) =ᵐ[timeMeasure.prod P]
        (box ℱ A).indicator (fun _ ↦ A.direction) := indicatorConstLp_coeFn
    filter_upwards [he] with q hq
    change r A • atomClass ℱ P A q = _
    rw [hq]
    by_cases hq' : q ∈ box ℱ A
    · rw [indicator_of_mem hq']
      exact (ite_eq_left hq').symm
    · rw [indicator_of_notMem hq',smul_zero,ite_eq_right (show ¬(q.1 ∈ Ioc A.left A.right ∧ q.2 ∈ A.event) from hq')]
  have h' : ∀ᵐ q ∂timeMeasure.prod P, ∀ A : r.support,
      (r A.1 • atomClass ℱ P A.1 : Lp E 2 (timeMeasure.prod P)) q =
        if q.1 ∈ Ioc A.1.left A.1.right ∧ q.2 ∈ A.1.event then r A.1 • A.1.direction else 0 :=
    ae_all_iff.mpr (fun A ↦ h A.1 A.2)
  filter_upwards [h'] with q hq
  rw [FinitePredictableGrid.field, Finset.sum_apply]
  rw [Finset.sum_coe_sort r.support (fun A : Atom (E := E) ℱ ↦
    if q.1 ∈ Ioc A.left A.right ∧ q.2 ∈ A.event then r A • A.direction else 0)]
  apply Finset.sum_congr rfl
  intro A hA
  exact hq ⟨A,hA⟩

/-- Approximation by literal finite rectangle sums uses the actual product L² topology. -/
theorem exists_sequence (f : Lp E 2 (timeMeasure.prod P))
    (hf : AEStronglyMeasurable[ℱ.predictable] f (timeMeasure.prod P)) :
    ∃ r : ℕ → Raw (E := E) ℱ, Tendsto (fun n ↦ evaluate ℱ P (r n)) atTop (𝓝 f) := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (mem_closure ℱ P f hf)
  choose r hr using hg
  exact ⟨r, by simpa only [hr] using ht⟩

end BCCK.LiteralPredictableDensity
