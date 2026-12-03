module
public import BCCK.GasketCoding
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

/-! # Actual uniform ternary product probability and its gasket coding image

The coding image is an auxiliary probability on the Euclidean plane. No
Hausdorff measure identification or ball-mass estimate is asserted. -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section
namespace BCCK.GasketDigitProbability
open GasketCoding

/-- A genuine uniform probability on the three original digits. -/
def digit : Measure (Fin 3) := uniformOn univ
instance : IsProbabilityMeasure digit := by unfold digit; infer_instance

theorem digit_singleton (i : Fin 3) : digit {i} = (3:ℝ≥0∞)⁻¹ := by
  rw [digit,uniformOn_univ,Measure.count_singleton]
  norm_num

/-- The actual countable product of the three-digit probabilities. -/
def probability : Measure Digits := Measure.infinitePi (fun _ : ℕ ↦ digit)
instance : IsProbabilityMeasure probability := by unfold probability; infer_instance

/-- The event that the first n original digits agree with a specified stream. -/
def cylinder (a : Digits) (n : ℕ) : Set Digits :=
  (↑(Finset.range n) : Set ℕ).pi (fun k ↦ {a k})

theorem measurableSet_cylinder (a : Digits) (n : ℕ) : MeasurableSet (cylinder a n) :=
  MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ ↦ measurableSet_singleton _)

/-- The exact probability of every finite prefix, including the empty prefix. -/
theorem cylinder_mass (a : Digits) (n : ℕ) :
    probability (cylinder a n) = (3:ℝ≥0∞)⁻¹^n := by
  rw [probability,cylinder,Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  simp only [digit_singleton,Finset.prod_const,Finset.card_range]

/-- A finite word is extended by genuine zero digits after its last position. -/
def extend {n : ℕ} (w : Fin n → Fin 3) : Digits := fun k ↦
  if h : k < n then w ⟨k,h⟩ else 0

def prefixCylinder {n : ℕ} (w : Fin n → Fin 3) : Set Digits :=
  {a | ∀ i : Fin n, a i.val = w i}

theorem prefixCylinder_eq {n : ℕ} (w : Fin n → Fin 3) :
    prefixCylinder w = cylinder (extend w) n := by
  ext a
  simp only [prefixCylinder,cylinder,Set.mem_ofPred_eq,Set.mem_pi,Finset.mem_coe,
    Finset.mem_range,Set.mem_singleton_iff]
  constructor
  · intro ha k hk
    simpa only [extend,dite_eq_left hk] using ha ⟨k,hk⟩
  · intro ha i
    simpa only [extend,dite_eq_left i.isLt] using ha i.val i.isLt

theorem prefixCylinder_mass {n : ℕ} (w : Fin n → Fin 3) :
    probability (prefixCylinder w) = (3:ℝ≥0∞)⁻¹^n := by
  rw [prefixCylinder_eq,cylinder_mass]

/-- Exact prefix agreement places the actual coded point in the specified real cell. -/
theorem coding_mem_prefix {n : ℕ} (w : Fin n → Fin 3) {a : Digits}
    (ha : a ∈ prefixCylinder w) :
    (coding a).val ∈ GasketAddresses.word (extend w) n ''
      (GasketCompactSet.compact : Set GasketCompactSet.Plane) := by
  have he : ∀ k < n, a k = extend w k := by
    intro k hk
    simpa only [extend,dite_eq_left hk] using ha ⟨k,hk⟩
  rw [← word_eq_of_prefix a (extend w) n he]
  exact prefix_mem a n
/-- The actual coding map regarded in the original Euclidean plane. -/
theorem measurable_planeCoding :
    Measurable (fun a : Digits ↦ (coding a).val) :=
  continuous_subtype_val.measurable.comp measurable_coding

/-- Auxiliary geometric coding probability; no Hausdorff identification is asserted. -/
def planeMeasure : Measure GasketCompactSet.Plane :=
  probability.map (fun a : Digits ↦ (coding a).val)

instance : IsProbabilityMeasure planeMeasure :=
  (Measure.isProbabilityMeasure_map_iff measurable_planeCoding.aemeasurable).mpr inferInstance

/-- The auxiliary original-plane probability is genuinely concentrated on the actual compact. -/
theorem planeMeasure_compact :
    planeMeasure (GasketCompactSet.compact : Set GasketCompactSet.Plane) = 1 := by
  rw [planeMeasure,Measure.map_apply measurable_planeCoding
    GasketCompactSet.compact.isCompact.isClosed.measurableSet]
  have he : (fun a : Digits ↦ (coding a).val) ⁻¹'
      (GasketCompactSet.compact : Set GasketCompactSet.Plane) = univ := by
    ext a
    simp only [mem_preimage,mem_univ,iff_true]
    exact (coding a).property
  rw [he,measure_univ]
end BCCK.GasketDigitProbability
