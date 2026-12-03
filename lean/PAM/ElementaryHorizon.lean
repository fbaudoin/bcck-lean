module

public import PAM.ElementaryPredictableLp

/-!
# Exact clipping of elementary predictable fields

Clipping retains every original coefficient and site. A row beginning after the
horizon becomes an empty interval, without imposing boundedness on coefficients.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.ElementaryHorizon

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Clip an elementary interval at a finite horizon, retaining admissibility. -/
def clipAtom (t : ℝ≥0) (A : IntrinsicSimpleIntegral.Atom N) :
    IntrinsicSimpleIntegral.Atom N where
  left := A.left
  right := max A.left (min A.right t)
  ordered := le_max_left _ _
  site := A.site
  coefficient := A.coefficient
  measurable := A.measurable
  memLp := A.memLp

/-- The actual finite presentation of the horizon-clipped field. -/
def clipRaw (t : ℝ≥0) : IntrinsicSimpleIntegral.Raw N →ₗ[ℝ] IntrinsicSimpleIntegral.Raw N :=
  Finsupp.linearCombination ℝ (fun A ↦ Finsupp.single (clipAtom N t A) 1)

/-- Clipped elementary time support is exactly intersection with the horizon. -/
theorem mem_clip_interval (t u : ℝ≥0) (A : IntrinsicSimpleIntegral.Atom N) :
    u ∈ Ioc A.left (max A.left (min A.right t)) ↔
      u ∈ Ioc 0 t ∧ u ∈ Ioc A.left A.right := by
  constructor
  · rintro ⟨hlt, hu⟩
    have hm : u ≤ min A.right t :=
      (le_max_iff.mp hu).resolve_left (not_le_of_gt hlt)
    exact ⟨⟨lt_of_le_of_lt bot_le hlt, (le_min_iff.mp hm).2⟩,
      hlt, (le_min_iff.mp hm).1⟩
  · rintro ⟨ht, hA⟩
    exact ⟨hA.1, le_max_of_le_right (le_min hA.2 ht.2)⟩

/-- The physical spatial vector is unchanged, including its inverse original mass. -/
theorem atomVector_clip (G : LocallyFiniteGraph.WeightedGraph V) (t : ℝ≥0)
    (A : IntrinsicSimpleIntegral.Atom N) :
    ElementarySpatialField.atomVector G N (clipAtom N t A) =
      ElementarySpatialField.atomVector G N A := rfl

/-- Exact pointwise horizon clipping for each spatial elementary atom. -/
theorem atomField_clip (G : LocallyFiniteGraph.WeightedGraph V) (t : ℝ≥0)
    (A : IntrinsicSimpleIntegral.Atom N) (u : ℝ≥0) (ω : Ω) :
    ElementarySpatialField.atomField G N (clipAtom N t A) u ω =
      (Ioc 0 t).indicator (fun _ ↦ ElementarySpatialField.atomField G N A u ω) u := by
  simp only [ElementarySpatialField.atomField]
  rw [atomVector_clip]
  change PredictableStep.step A.left (max A.left (min A.right t)) A.coefficient u ω •
    ElementarySpatialField.atomVector G N A = _
  have hmem := mem_clip_interval N t u A
  by_cases ht : u ∈ Ioc 0 t <;> by_cases hA : u ∈ Ioc A.left A.right <;>
    simp_all [PredictableStep.step]

/-- Exact pointwise horizon clipping for every actual finite spatial field. -/
theorem fieldMap_clip (G : LocallyFiniteGraph.WeightedGraph V) (t : ℝ≥0)
    (r : IntrinsicSimpleIntegral.Raw N) (u : ℝ≥0) (ω : Ω) :
    ElementarySpatialField.fieldMap G N (clipRaw N t r) u ω =
      (Ioc 0 t).indicator (fun _ ↦ ElementarySpatialField.fieldMap G N r u ω) u := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs =>
    simp only [map_add, Pi.add_apply, hr, hs]
    by_cases hu : u ∈ Ioc 0 t <;> simp [hu]
  | single A c =>
    simp only [clipRaw, Finsupp.linearCombination_single, map_smul,
      ElementarySpatialField.fieldMap, Finsupp.linearCombination_single,
      one_smul, Pi.smul_apply, atomField_clip]
    by_cases hu : u ∈ Ioc 0 t <;> simp [hu]

/-- A clipped stochastic atom uses the actual two endpoint minima. -/
theorem atomIntegral_clip (t : ℝ≥0) (A : IntrinsicSimpleIntegral.Atom N) (ω : Ω) :
    IntrinsicSimpleIntegral.atomIntegral N (clipAtom N t A) ω =
      A.coefficient ω * (N.W (min A.right t) A.site ω - N.W (min A.left t) A.site ω) := by
  by_cases h : A.left ≤ t
  · have hm : A.left ≤ min A.right t := le_min A.ordered h
    simp [IntrinsicSimpleIntegral.atomIntegral, clipAtom, max_eq_right hm, min_eq_left h]
  · have ht : t ≤ A.left := le_of_not_ge h
    have htr : t ≤ A.right := ht.trans A.ordered
    simp [IntrinsicSimpleIntegral.atomIntegral, clipAtom, min_eq_right ht,
      min_eq_right htr, max_eq_left ht]

/-- Every clipped atom has a genuine coefficient-times-increment formula measurable
at the horizon, including rows whose original left endpoint lies in the future. -/
theorem measurable_atomIntegral_clip (t : ℝ≥0) (A : IntrinsicSimpleIntegral.Atom N) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ t]
      (IntrinsicSimpleIntegral.atomIntegral N (clipAtom N t A)) := by
  by_cases h : A.left ≤ t
  · have hc := A.measurable.mono
      ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).mono h) le_rfl
    have hr := SpatialNoiseFiltration.measurable_completedNatural N.W N.measurable
      (μ := μ) (min_le_right A.right t) A.site
    have hl := SpatialNoiseFiltration.measurable_completedNatural N.W N.measurable
      (μ := μ) (min_le_right A.left t) A.site
    convert hc.mul (hr.sub hl) using 1
    funext ω
    exact atomIntegral_clip N t A ω
  · have ht : t ≤ A.left := le_of_not_ge h
    have htr : t ≤ A.right := ht.trans A.ordered
    have hz : IntrinsicSimpleIntegral.atomIntegral N (clipAtom N t A) = fun _ ↦ 0 := by
      funext ω
      rw [atomIntegral_clip, min_eq_right ht, min_eq_right htr]
      simp
    rw [hz]
    exact measurable_const

/-- Clipping a raw presentation retains its original finite coefficient sum. -/
theorem rawIntegralMap_clip (t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N) :
    IntrinsicSimpleIntegral.rawIntegralMap N (clipRaw N t r) =
      fun ω ↦ ∑ A ∈ r.support, r A *
        IntrinsicSimpleIntegral.atomIntegral N (clipAtom N t A) ω := by
  classical
  rw [clipRaw, Finsupp.apply_linearCombination]
  simp only [Function.comp_def, IntrinsicSimpleIntegral.rawIntegralMap,
    Finsupp.linearCombination_single, one_smul]
  ext ω
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- The finite clipped integral has the actual endpoint-minimum increment formula. -/
theorem rawIntegralMap_clip_apply (t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N) (ω : Ω) :
    IntrinsicSimpleIntegral.rawIntegralMap N (clipRaw N t r) ω =
      ∑ A ∈ r.support, r A * (A.coefficient ω *
        (N.W (min A.right t) A.site ω - N.W (min A.left t) A.site ω)) := by
  rw [rawIntegralMap_clip]
  simp only [atomIntegral_clip]

/-- Every finite horizon-clipped stochastic integral is measurable in the completed
natural filtration at that horizon, without coefficient boundedness. -/
theorem measurable_rawIntegralMap_clip (t : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ t]
      (IntrinsicSimpleIntegral.rawIntegralMap N (clipRaw N t r)) := by
  rw [rawIntegralMap_clip]
  exact Finset.measurable_fun_sum r.support (fun A _ ↦
    (measurable_atomIntegral_clip N t A).const_mul (r A))

/-- The L² class of each finite horizon integral has an a.e. strongly measurable
representative in the completed natural filtration at its horizon. -/
theorem aestronglyMeasurable_integralMap_clip (t : ℝ≥0)
    (r : IntrinsicSimpleIntegral.Raw N) :
    AEStronglyMeasurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ t]
      (IntrinsicSimpleIntegral.integralMap N (clipRaw N t r)) μ :=
  (measurable_rawIntegralMap_clip N t r).stronglyMeasurable.aestronglyMeasurable.congr
    (IntrinsicSimpleIntegral.integralMap_ae_eq N (clipRaw N t r)).symm

end PAM.ElementaryHorizon
