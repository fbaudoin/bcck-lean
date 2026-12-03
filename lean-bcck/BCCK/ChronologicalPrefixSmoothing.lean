module

public import BCCK.ChronologicalSpatialContraction
public import BCCK.GivenRandomizeSections

/-! # The original predictable coefficient with only its prior chaos slots smoothed -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ChronologicalPrefixSmoothing
open PAM.OrderedWienerTensor
open BCCK.ChronologicalSpatialContraction (rowValue)

section SlotTensor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def algebraic : (n : ℕ) → (Fin n → E →L[ℝ] E) → Power E n →L[ℝ] Power E n
  | 0, _ => ContinuousLinearMap.id ℝ _
  | n + 1, F => TensorProduct.mapL (F 0) (algebraic n (fun j ↦ F j.succ))

private theorem algebraic_pure (n : ℕ) (F : Fin n → E →L[ℝ] E) (v : Fin n → E) :
    algebraic n F (pure E v) = pure E (fun i ↦ F i (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.mapL (F 0) (algebraic n (fun j ↦ F j.succ))
      (v 0 ⊗ₜ[ℝ] pure E (fun i : Fin n ↦ v i.succ)) =
      F 0 (v 0) ⊗ₜ[ℝ] pure E (fun i : Fin n ↦ F i.succ (v i.succ))
    rw [TensorProduct.mapL_tmul, ih]

/-- Completed deterministic tensor action with a bounded map for each slot. -/
def slots (n : ℕ) (F : Fin n → E →L[ℝ] E) : HilbertPower E n →L[ℝ] HilbertPower E n :=
  (algebraic n F).completion

theorem slots_pure (n : ℕ) (F : Fin n → E →L[ℝ] E) (v : Fin n → E) :
    slots n F (pureHilbert E v) = pureHilbert E (fun i ↦ F i (v i)) := by
  rw [slots, pureHilbert, ContinuousLinearMap.completion_apply_coe, algebraic_pure]
  rfl

private theorem norm_algebraic_le (n : ℕ) (F : Fin n → E →L[ℝ] E) (h : ∀ j, ‖F j‖ ≤ 1) :
    ‖algebraic n F‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    change ‖TensorProduct.mapL (F 0) (algebraic n (fun j ↦ F j.succ))‖ ≤ 1
    apply (TensorProduct.norm_mapL_le (F 0) _).trans
    simpa only [mul_one] using
      mul_le_mul (h 0) (ih (fun j ↦ F j.succ) (fun j ↦ h j.succ)) (norm_nonneg _) zero_le_one

theorem norm_slots_le (n : ℕ) (F : Fin n → E →L[ℝ] E) (h : ∀ j, ‖F j‖ ≤ 1) :
    ‖slots n F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro k
  induction k using Completion.induction_on with
  | hp => exact isClosed_le ((slots n F).continuous.norm) (continuous_const.mul continuous_norm)
  | ih k =>
    rw [slots, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact (algebraic n F).le_of_opNorm_le (norm_algebraic_le n F h) _

end SlotTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (S : H →L[ℝ] H)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "T" => TemporalNoise.Space H
local notation "Q" => PAM.OrderedWienerCompletion.Rectangle H
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "V" => GivenChronologicalRows.Value D basis
local notation "M" => ChronologicalSpatialContraction.kernel S D basis

/-- The last site stays unchanged. The earlier time intervals and sites keep the original order. -/
def rectangle (n : ℕ) (r : Q) : Q :=
  { r with site := fun j ↦ if j < n then S (r.site j) else r.site j }

/-- Smooth every prior deterministic tensor slot, while preserving the last one. -/
def tensor (n : ℕ) : HilbertPower T (n + 1) →L[ℝ] HilbertPower T (n + 1) :=
  slots (n + 1) (fun i ↦ if i.val < n then TemporalContractionLift.operator S
    else ContinuousLinearMap.id ℝ T)

omit [CompleteSpace H] in
theorem tensor_rectangle (n : ℕ) (r : Q) :
    tensor S n (GivenChronologicalCreation.rectangle (n + 1) r) =
      GivenChronologicalCreation.rectangle (n + 1) (rectangle S n r) := by
  simp only [tensor, GivenChronologicalCreation.rectangle, slots_pure]
  congr 1
  funext i
  by_cases hi : i.val < n
  · simp only [hi, ite_true, rectangle, ChronologicalSpatialContraction.interval]
  · simp only [hi, ite_false, ContinuousLinearMap.id_apply, rectangle]

theorem mapsTo_kernel (n : ℕ) :
    MapsTo (tensor S n) (K (n + 1) : Set (HilbertPower T (n + 1))) (K (n + 1)) := by
  have hK : IsClosed (K (n + 1) : Set (HilbertPower T (n + 1))) := by
    change IsClosed (range (GivenChronologicalCreation.tensor D basis (n + 1)))
    rw [GivenChronologicalCreation.range_tensor]
    exact isClosed_closure
  have hKr : (K (n + 1) : Set (HilbertPower T (n + 1))) =
      closure (range (GivenChronologicalCreation.raw (H := H) (n + 1))) :=
    GivenChronologicalCreation.range_tensor D basis (n + 1)
  intro h hh
  apply closure_minimal (s := range (GivenChronologicalCreation.raw (H := H) (n + 1)))
    (t := (tensor S n) ⁻¹' (K (n + 1) : Set (HilbertPower T (n + 1)))) ?_
    (hK.preimage (tensor S n).continuous) (hKr ▸ hh)
  rintro _ ⟨c, rfl⟩
  change tensor S n (GivenChronologicalCreation.raw (n + 1) c) ∈ K (n + 1)
  classical
  simp only [GivenChronologicalCreation.raw, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul]
  apply Submodule.sum_mem
  intro r _
  apply Submodule.smul_mem
  rw [tensor_rectangle]
  exact (GivenChronologicalCreation.kernelRectangle_val D basis (n + 1) (rectangle S n r)) ▸
    (GivenChronologicalCreation.kernelRectangle D basis (n + 1) (rectangle S n r)).property

/-- Prior-only smoothing on the original chronological space. -/
def kernel (n : ℕ) : K (n + 1) →L[ℝ] K (n + 1) :=
  ((tensor S n).comp (K (n + 1)).subtypeL).codRestrict _ (fun h ↦
    mapsTo_kernel S D basis n h.property)

theorem norm_kernel_le (hS : ‖S‖ ≤ 1) (n : ℕ) : ‖kernel S D basis n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro h
  change ‖tensor S n h.val‖ ≤ 1 * ‖h.val‖
  apply (tensor S n).le_of_opNorm_le
  unfold tensor
  apply norm_slots_le
  intro j
  by_cases hj : j.val < n
  · rw [ite_eq_left hj]
    exact (TemporalContractionLift.norm_operator_le S).trans hS
  · rw [ite_eq_right hj]
    exact ContinuousLinearMap.norm_id_le

theorem kernel_rectangle (n : ℕ) (r : Q) :
    kernel S D basis n (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r) =
      GivenChronologicalCreation.kernelRectangle D basis (n + 1) (rectangle S n r) := by
  apply Subtype.ext
  change tensor S n (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r).val = _
  simp only [GivenChronologicalCreation.kernelRectangle_val, tensor_rectangle]

/-- In the prior degree, the prefix-smoothed rectangle equals the full-smoothed one. -/
theorem prior_rectangle (n : ℕ) (r : Q) :
    GivenChronologicalCreation.kernelRectangle D basis n (rectangle S n r) =
      M n (GivenChronologicalCreation.kernelRectangle D basis n r) := by
  rw [ChronologicalSpatialContraction.kernel_rectangle]
  apply Subtype.ext
  simp only [GivenChronologicalCreation.kernelRectangle_val, GivenChronologicalCreation.rectangle]
  congr 1
  funext i
  simp only [rectangle, i.isLt, ite_true, ChronologicalSpatialContraction.rectangle]

local instance valueNormedSpace (n : ℕ) : NormedSpace ℝ (V n) :=
  Completion.instNormedSpace ℝ (H ⊗[ℝ] K n)

/-- The independent deterministic row action leaves its last spatial factor untouched. -/
def priorValue (n : ℕ) : V n →L[ℝ] V n :=
  (TensorProduct.mapL (ContinuousLinearMap.id ℝ H) (M n)).completion

theorem priorValue_tmul (n : ℕ) (v : H) (h : K n) :
    priorValue S D basis n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : V n) =
      ((v ⊗ₜ[ℝ] M n h : H ⊗[ℝ] K n) : V n) := by
  rw [priorValue, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
    ContinuousLinearMap.id_apply]

/-- The last deterministic time row keeps all its original cutoff coordinates. -/
theorem row_kernel (n : ℕ) (h : K (n + 1)) :
    GivenChronologicalRows.row D basis n (kernel S D basis n h) =
      (priorValue S D basis n).compLpL 2 Time (GivenChronologicalRows.row D basis n h) := by
  have he := ChronologicalRectangleDensity.ext_rectangles D basis (n + 1)
    ((GivenChronologicalRows.row D basis n).toContinuousLinearMap.comp (kernel S D basis n))
    (((priorValue S D basis n).compLpL 2 Time).comp
      (GivenChronologicalRows.row D basis n).toContinuousLinearMap) (fun r ↦ by
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          kernel_rectangle, GivenRowRectangles.row_rectangle]
        simp only [PositiveTimeFieldRealization.interval, ChronologicalSpatialContraction.map_indicator,
          GivenRowRectangles.rectangleValue, priorValue_tmul]
        rw [prior_rectangle]
        simp only [rectangle, lt_irrefl, ite_false])
  exact congrArg (fun L : K (n + 1) →L[ℝ] Lp (V n) 2 Time ↦ L h) he

variable [P.IsComplete]
local notation "Target" => GivenChronologicalCreation.Target D
local notation "ν" => Measure.prod Time P

/-- Apply a fixed deterministic spatial map to the actual original predictable class. -/
def predictable : Target →L[ℝ] Target :=
  ((S.compLpL 2 ν).comp (Target).subtypeL).codRestrict _ (fun u ↦ by
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    exact (S.continuous.comp_aestronglyMeasurable
      (mem_lpMeas_iff_aestronglyMeasurable.mp u.property)).congr
      (ContinuousLinearMap.coeFn_compLpL S u.val).symm)

omit [CompleteSpace H] in
theorem predictable_ae (u : Target) :
    (predictable S D u).val =ᵐ[ν] fun q ↦ S (u.val q) :=
  ContinuousLinearMap.coeFn_compLpL S u.val

omit [P.IsComplete] in
private theorem word_congr {y z : ℕ → H} (n : ℕ) (a b : ℕ → ℝ≥0)
    (h : ∀ j < n, y j = z j) :
    PAM.OrderedWienerRectangles.word D.indexedNoise a b y n =
      PAM.OrderedWienerRectangles.word D.indexedNoise a b z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PAM.OrderedWienerRectangles.word, h n (Nat.lt_succ_self n),
      ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))]

/-- The original fully smoothed last predictable row is the deterministic spatial
action on the original prior-smoothed predictable coefficient. -/
theorem lift_kernel (n : ℕ) (h : K (n + 1)) :
    GivenChronologicalCreation.lift D basis n (M (n + 1) h) =
      predictable S D (GivenChronologicalCreation.lift D basis n (kernel S D basis n h)) := by
  have he := ChronologicalRectangleDensity.ext_rectangles D basis (n + 1)
    ((GivenChronologicalCreation.lift D basis n).toContinuousLinearMap.comp (M (n + 1)))
    ((predictable S D).comp ((GivenChronologicalCreation.lift D basis n).toContinuousLinearMap.comp
      (kernel S D basis n))) (fun r ↦ by
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          ChronologicalSpatialContraction.kernel_rectangle, kernel_rectangle]
        apply Subtype.ext
        apply Lp.ext
        filter_upwards [GivenChronologicalCreation.lift_kernelRectangle_ae D basis n
          (ChronologicalSpatialContraction.rectangle S r),
          GivenChronologicalCreation.lift_kernelRectangle_ae D basis n (rectangle S n r),
          predictable_ae S D (GivenChronologicalCreation.lift D basis n
            (GivenChronologicalCreation.kernelRectangle D basis (n + 1) (rectangle S n r)))]
          with q hfull hprior hsp
        rw [hfull, hsp]
        rw [hprior]
        have hword := word_congr D n r.left r.right
          (y := (ChronologicalSpatialContraction.rectangle S r).site)
          (z := (rectangle S n r).site) (fun j hj ↦ by
            simp only [ChronologicalSpatialContraction.rectangle, rectangle, hj, ite_true])
        by_cases ht : q.1 ∈ Ioc (r.left n) (r.right n)
        · simp only [ChronologicalSpatialContraction.rectangle, rectangle, lt_irrefl, ite_false,
            indicator_of_mem ht, map_smul]
          exact congrArg (fun c : ℝ ↦ c • S (r.site n)) (congrFun hword q.2)
        · simp only [ChronologicalSpatialContraction.rectangle, rectangle, indicator_of_notMem ht,
            map_zero])
  exact congrArg (fun L : K (n + 1) →L[ℝ] Target ↦ L h) he

end BCCK.ChronologicalPrefixSmoothing
