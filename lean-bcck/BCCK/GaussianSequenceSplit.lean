module
public import BCCK.GaussianProductMix
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne

/-! # Genuine prefix/tail decomposition of the standard Gaussian sequence

Original coordinate independence gives an actual product law for every finite
prefix and the remaining sequence. The literal measurable inverse reconstructs
the same sequence, and componentwise mixing respects this decomposition.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianSequenceSplit
local notation "Γ" => GaussianProductMix.law ℕ

/-- The literal first n coordinates of the original sequence. -/
def head (n : ℕ) (x : ℕ → ℝ) : Fin n → ℝ := fun i ↦ x i

/-- The literal remaining sequence, with its original coordinate values. -/
def tail (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun i ↦ x (n+i)

/-- Its actual finite Gaussian marginal law. -/
theorem map_head (n : ℕ) : (Γ).map (head n) =
    Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
  unfold head
  have he := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ gaussianReal 0 1) (f := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective
  simpa only [Measure.infinitePi_eq_pi, head] using he

/-- The remaining coordinates retain the genuine standard product law. -/
theorem map_tail (n : ℕ) : (Γ).map (tail n) = Γ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ gaussianReal 0 1)
    (f := fun i : ℕ ↦ n+i) (fun _ _ h ↦ Nat.add_left_cancel h)

local notation "m" => (fun i : ℕ ↦
  MeasurableSpace.comap (fun x : ℕ → ℝ ↦ x i) (inferInstance : MeasurableSpace ℝ))

/-- Original coordinate independence derives independence of the entire prefix and tail. -/
theorem indep_head_tail (n : ℕ) : IndepFun (head n) (tail n) Γ := by
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    fun i ↦ (measurable_pi_apply i).comap_le
  have hi : iIndep m Γ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
  have hdis : Disjoint (Iio n) (Ici n) := disjoint_left.mpr (fun i hi hj ↦ Nat.not_lt_of_ge hj hi)
  have hblock := indep_iSup_of_disjoint hle hi hdis
  have hhead : MeasurableSpace.comap (head n) (inferInstance : MeasurableSpace (Fin n → ℝ)) ≤
      ⨆ i ∈ Iio n, m i := by
    rw [show head n = (fun x i ↦ x (i : ℕ)) from rfl, MeasurableSpace.comap_process_pi]
    exact iSup_le (fun i : Fin n ↦ le_iSup_of_le (i : ℕ) (le_iSup_of_le i.isLt le_rfl))
  have htail : MeasurableSpace.comap (tail n) (inferInstance : MeasurableSpace (ℕ → ℝ)) ≤
      ⨆ i ∈ Ici n, m i := by
    rw [show tail n = (fun x i ↦ x (n+i)) from rfl, MeasurableSpace.comap_process_pi]
    exact iSup_le (fun i : ℕ ↦ le_iSup_of_le (n+i)
      (le_iSup_of_le (Nat.le_add_right n i) le_rfl))
  exact indep_of_indep_of_le hblock hhead htail

/-- Literal finite prefix and remaining infinite sequence have their genuine product law. -/
theorem measurePreserving_split (n : ℕ) :
    MeasurePreserving (fun x : ℕ → ℝ ↦ (head n x,tail n x)) Γ
      ((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).prod Γ) := by
  refine ⟨by unfold head tail; fun_prop, ?_⟩
  have hh : Measurable (head n) := by unfold head; fun_prop
  have ht : Measurable (tail n) := by unfold tail; fun_prop
  rw [(indep_head_tail n).map_prod_eq_prod_map_map hh.aemeasurable ht.aemeasurable,
    map_head, map_tail]

/-- Reconstruct the literal original sequence from its prefix and tail. -/
def join (n : ℕ) (q : (Fin n → ℝ) × (ℕ → ℝ)) : ℕ → ℝ :=
  fun i ↦ if hi : i < n then q.1 ⟨i,hi⟩ else q.2 (i-n)

/-- Literal reassembly is jointly measurable in its finite and infinite coordinates. -/
theorem measurable_join (n : ℕ) : Measurable (join n) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i < n
  · simpa only [join, dite_eq_left hi, Function.comp_def] using
      (measurable_pi_apply (⟨i,hi⟩ : Fin n)).comp measurable_fst
  · simpa only [join, dite_eq_right hi, Function.comp_def] using
      (measurable_pi_apply (i-n)).comp measurable_snd

/-- Reassembly retains every finite initial coordinate. -/
theorem head_join (n : ℕ) (q : (Fin n → ℝ) × (ℕ → ℝ)) : head n (join n q) = q.1 := by
  funext i
  simp only [head, join, dite_eq_left i.isLt]

/-- Reassembly retains every remaining coordinate. -/
theorem tail_join (n : ℕ) (q : (Fin n → ℝ) × (ℕ → ℝ)) : tail n (join n q) = q.2 := by
  funext i
  simp only [tail, join, dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)),
    Nat.add_sub_cancel_left]

/-- Splitting and reassembly recover the original sequence pointwise. -/
theorem join_split (n : ℕ) (x : ℕ → ℝ) : join n (head n x,tail n x) = x := by
  funext i
  by_cases hi : i < n
  · simp only [join, dite_eq_left hi, head]
  · simp only [join, dite_eq_right hi, tail, Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

/-- The literal split is an actual measurable equivalence, without changing any coordinate. -/
def equivalence (n : ℕ) : (ℕ → ℝ) ≃ᵐ ((Fin n → ℝ) × (ℕ → ℝ)) where
  toFun x := (head n x,tail n x)
  invFun := join n
  left_inv := join_split n
  right_inv q := Prod.ext (head_join n q) (tail_join n q)
  measurable_toFun := by
    change Measurable (fun x : ℕ → ℝ ↦ (head n x,tail n x))
    unfold head tail
    fun_prop
  measurable_invFun := measurable_join n

/-- The measurable inverse transports the proved product law back to the original law. -/
theorem measurePreserving_join (n : ℕ) :
    MeasurePreserving (join n)
      ((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).prod Γ) Γ := by
  have he : MeasurePreserving (equivalence n) Γ
      ((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).prod Γ) := measurePreserving_split n
  exact he.symm

/-- Literal coordinate mixing respects this actual finite-prefix/tail reassembly. -/
theorem mix_join (a : ℝ) (n : ℕ) (x : ℕ → ℝ) (q : (Fin n → ℝ) × (ℕ → ℝ)) :
    GaussianProductMix.mix a (x,join n q) =
      join n (PAM.GaussianMehler.mixPi a (head n x,q.1),
        GaussianProductMix.mix a (tail n x,q.2)) := by
  funext i
  by_cases hi : i < n
  · simp only [GaussianProductMix.mix, join, dite_eq_left hi, PAM.GaussianMehler.mixPi,
      PAM.GaussianMehler.mix, head]
  · simp only [GaussianProductMix.mix, join, dite_eq_right hi, tail,
      Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

end BCCK.GaussianSequenceSplit
