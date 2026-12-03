module
public import BCCK.LiteralPredictableDensity
public import PAM.PredictableRestriction

/-! # Literal predictable rectangles clipped to one actual horizon

Every clipped atom retains its left-past measurability: a start after the horizon
has the empty event. The literal clipped finite presentation agrees with the
existing continuous predictable restriction. Its density sequence has all
endpoints below the same horizon, with no new future-energy assumption.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.LiteralPredictableHorizon
open LiteralPredictableDensity
open PAM.HilbertStepEnergy (timeMeasure)
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]

def atomPredictable (A : Atom (E := E) ℱ) : PAM.PredictableHilbertLp.Space E ℱ P :=
  ⟨atomClass ℱ P A, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨(box ℱ A).indicator (fun _ ↦ A.direction),
      stronglyMeasurable_const.indicator (measurableSet_predictable_Ioc_prod
        A.left A.right A.measurable_event), indicatorConstLp_coeFn⟩⟩

def evaluate : Raw (E := E) ℱ →ₗ[ℝ] PAM.PredictableHilbertLp.Space E ℱ P :=
  Finsupp.linearCombination ℝ (atomPredictable ℱ P)

theorem evaluate_val (r : Raw (E := E) ℱ) :
    (evaluate ℱ P r).val = LiteralPredictableDensity.evaluate ℱ P r := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs => simp only [map_add, Submodule.coe_add, hr, hs]
  | single A c => simp [evaluate, LiteralPredictableDensity.evaluate, atomPredictable]

def clipAtom (T : ℝ≥0) (A : Atom (E := E) ℱ) : Atom (E := E) ℱ where
  left := min A.left T
  right := min A.right T
  event := if A.left ≤ T then A.event else ∅
  measurable_event := by
    by_cases h : A.left ≤ T
    · have hm : MeasurableSet[ℱ (min A.left T)] A.event :=
        (min_eq_left h).symm ▸ A.measurable_event
      simpa only [h, ite_true] using hm
    · simp only [h, ite_false, MeasurableSet.empty]
  direction := A.direction

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem box_clipAtom (T : ℝ≥0) (A : Atom (E := E) ℱ) :
    box ℱ (clipAtom ℱ T A) = (Ioc 0 T ×ˢ univ) ∩ box ℱ A := by
  ext q
  by_cases ha : A.left ≤ T
  · simp only [box, clipAtom, ha, ite_true, min_eq_left ha, mem_prod, mem_Ioc,
      le_min_iff, mem_inter_iff, mem_univ, and_true]
    constructor
    · rintro ⟨⟨hleft, hright, hT⟩, hA⟩
      exact ⟨⟨(bot_le : (0 : ℝ≥0) ≤ A.left).trans_lt hleft, hT⟩, ⟨hleft, hright⟩, hA⟩
    · rintro ⟨⟨_, hT⟩, ⟨hleft, hright⟩, hA⟩
      exact ⟨⟨hleft, hright, hT⟩, hA⟩
  · simp only [box, clipAtom, ha, ite_false, mem_prod,
      mem_inter_iff, mem_Ioc, mem_univ, and_true]
    constructor
    · rintro ⟨_, hfalse⟩
      exact hfalse.elim
    · rintro ⟨⟨_, hT⟩, ⟨hleft, _⟩, _⟩
      exact (ha (hleft.le.trans hT)).elim

def clipRaw (T : ℝ≥0) : Raw (E := E) ℱ →ₗ[ℝ] Raw (E := E) ℱ :=
  Finsupp.lmapDomain ℝ ℝ (clipAtom ℱ T)

theorem horizon_atomPredictable (T : ℝ≥0) (A : Atom (E := E) ℱ) :
    PAM.PredictableRestriction.horizon ℱ P T (atomPredictable ℱ P A) =
      atomPredictable ℱ P (clipAtom ℱ T A) := by
  apply Subtype.ext
  apply Lp.ext
  have ho : (atomPredictable ℱ P A).val =ᵐ[timeMeasure.prod P]
      (box ℱ A).indicator (fun _ ↦ A.direction) :=
    indicatorConstLp_coeFn (hs := box_measurable ℱ A) (hμs := box_ne_top ℱ P A)
  have hc : (atomPredictable ℱ P (clipAtom ℱ T A)).val =ᵐ[timeMeasure.prod P]
      (box ℱ (clipAtom ℱ T A)).indicator (fun _ ↦ A.direction) :=
    indicatorConstLp_coeFn (hs := box_measurable ℱ (clipAtom ℱ T A))
      (hμs := box_ne_top ℱ P (clipAtom ℱ T A))
  filter_upwards [PAM.PredictableRestriction.horizon_ae_eq ℱ P T (atomPredictable ℱ P A),
    ho, hc] with q hh ho hc
  rw [hh, hc]
  have hid : (Ioc 0 T ×ˢ univ).indicator (atomPredictable ℱ P A).val q =
      (Ioc 0 T ×ˢ univ).indicator ((box ℱ A).indicator (fun _ ↦ A.direction)) q := by
    by_cases hq : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
    · simp only [indicator_of_mem hq, ho]
    · simp only [indicator_of_notMem hq]
  rw [hid, indicator_indicator, ← box_clipAtom ℱ T A]

theorem evaluate_clipRaw (T : ℝ≥0) (r : Raw (E := E) ℱ) :
    evaluate ℱ P (clipRaw ℱ T r) =
      PAM.PredictableRestriction.horizon ℱ P T (evaluate ℱ P r) := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs => simp only [map_add, hr, hs]
  | single A c =>
    simp only [clipRaw, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      evaluate, Finsupp.linearCombination_single, map_smul, horizon_atomPredictable]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem clipRaw_endpoints (T : ℝ≥0) (r : Raw (E := E) ℱ)
    (A : Atom (E := E) ℱ) (hA : A ∈ (clipRaw ℱ T r).support) :
    A.left ≤ T ∧ A.right ≤ T := by
  have hn : Finsupp.mapDomain (clipAtom ℱ T) r A ≠ 0 := Finsupp.mem_support_iff.mp hA
  obtain ⟨B, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hn
  exact ⟨min_le_right _ _, min_le_right _ _⟩

theorem exists_sequence (f : PAM.PredictableHilbertLp.Space E ℱ P) :
    ∃ r : ℕ → Raw (E := E) ℱ, Tendsto (fun n ↦ evaluate ℱ P (r n)) atTop (𝓝 f) := by
  obtain ⟨r, hr⟩ := LiteralPredictableDensity.exists_sequence ℱ P f.val
    (mem_lpMeas_iff_aestronglyMeasurable.mp f.property)
  refine ⟨r, tendsto_subtype_rng.mpr ?_⟩
  simpa only [evaluate_val] using hr

theorem exists_sequence_horizon (T : ℝ≥0) (f : PAM.PredictableHilbertLp.Space E ℱ P) :
    ∃ r : ℕ → Raw (E := E) ℱ,
      (∀ n A, A ∈ (r n).support → A.left ≤ T ∧ A.right ≤ T) ∧
      Tendsto (fun n ↦ evaluate ℱ P (r n)) atTop
        (𝓝 (PAM.PredictableRestriction.horizon ℱ P T f)) := by
  obtain ⟨r, hr⟩ := exists_sequence ℱ P f
  refine ⟨fun n ↦ clipRaw ℱ T (r n), fun n A hA ↦ clipRaw_endpoints ℱ T (r n) A hA, ?_⟩
  simp_rw [evaluate_clipRaw]
  exact (PAM.PredictableRestriction.horizon ℱ P T).continuous.continuousAt.tendsto.comp hr

omit [IsFiniteMeasure P] in
theorem horizon_eq_self (T : ℝ≥0) (f : PAM.PredictableHilbertLp.Space E ℱ P)
    (hf : ∀ᵐ q ∂timeMeasure.prod P, q.1 ∉ Ioc 0 T → f.val q = 0) :
    PAM.PredictableRestriction.horizon ℱ P T f = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [PAM.PredictableRestriction.horizon_ae_eq ℱ P T f, hf] with q hq hz
  rw [hq]
  by_cases ht : q.1 ∈ Ioc 0 T
  · exact indicator_of_mem (show q ∈ Ioc 0 T ×ˢ univ from ⟨ht, mem_univ _⟩) _
  · rw [indicator_of_notMem (show q ∉ Ioc 0 T ×ˢ (univ : Set Ω) from fun h ↦ ht h.1)]
    exact (hz ht).symm

theorem exists_sequence_supported (T : ℝ≥0) (f : PAM.PredictableHilbertLp.Space E ℱ P)
    (hf : ∀ᵐ q ∂timeMeasure.prod P, q.1 ∉ Ioc 0 T → f.val q = 0) :
    ∃ r : ℕ → Raw (E := E) ℱ,
      (∀ n A, A ∈ (r n).support → A.left ≤ T ∧ A.right ≤ T) ∧
      Tendsto (fun n ↦ evaluate ℱ P (r n)) atTop (𝓝 f) := by
  simpa only [horizon_eq_self ℱ P T f hf] using exists_sequence_horizon ℱ P T f

theorem exists_sequence_ambient (T : ℝ≥0) (f : Lp E 2 (timeMeasure.prod P))
    (hf : AEStronglyMeasurable[ℱ.predictable] f (timeMeasure.prod P))
    (hz : ∀ᵐ q ∂timeMeasure.prod P, q.1 ∉ Ioc 0 T → f q = 0) :
    ∃ r : ℕ → Raw (E := E) ℱ,
      (∀ n A, A ∈ (r n).support → A.left ≤ T ∧ A.right ≤ T) ∧
      Tendsto (fun n ↦ LiteralPredictableDensity.evaluate ℱ P (r n)) atTop (𝓝 f) := by
  let F : PAM.PredictableHilbertLp.Space E ℱ P :=
    ⟨f, mem_lpMeas_iff_aestronglyMeasurable.mpr hf⟩
  obtain ⟨r, he, hr⟩ := exists_sequence_supported ℱ P T F hz
  refine ⟨r, he, ?_⟩
  simpa only [evaluate_val] using tendsto_subtype_rng.mp hr

end BCCK.LiteralPredictableHorizon
