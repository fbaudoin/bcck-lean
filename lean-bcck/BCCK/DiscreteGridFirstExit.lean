module
public import BCCK.DiscreteMarkovGrid

/-! # The discrete first-exit estimate for a bounded drift per step -/

@[expose] public section
open Finset Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace BCCK.DiscreteGridFirstExit
open DiscreteMarkovGrid

variable {X : Type*} [MeasurableSpace X]

/-- The prefix has visited the outside set at some grid time, including time zero. -/
def exitSet (D : Set X) (n : ℕ) : Set (Prefix X n) := {a | ∃ i : Finset.Iic n, a i ∈ D}

theorem measurableSet_exitSet (D : Set X) (hD : MeasurableSet D) (n : ℕ) :
    MeasurableSet (exitSet D n) := by
  have heq : exitSet D n = ⋃ i : Finset.Iic n, (fun a : Prefix X n ↦ a i) ⁻¹' D := by
    ext a
    simp [exitSet]
  rw [heq]
  exact MeasurableSet.iUnion (fun i ↦ (measurable_pi_apply i) hD)

theorem mem_exitSet_append (D : Set X) (n : ℕ) (a : Prefix X n) (y : X) :
    append n a y ∈ exitSet D (n+1) ↔ a ∈ exitSet D n ∨ y ∈ D := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.1 ≤ n
    · left
      refine ⟨⟨i.1, Finset.mem_Iic.mpr h⟩, ?_⟩
      have he := congrFun (restrict_append n a y) ⟨i.1, Finset.mem_Iic.mpr h⟩
      change append n a y i = a ⟨i.1, Finset.mem_Iic.mpr h⟩ at he
      exact he ▸ hi
    · right
      have hi' : i = ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩ := by
        apply Subtype.ext
        exact le_antisymm (Finset.mem_Iic.mp i.2) (Nat.succ_le_of_lt (lt_of_not_ge h))
      rw [hi'] at hi
      change last (n+1) (append n a y) ∈ D at hi
      simpa only [last_append] using hi
  · rintro (⟨i, hi⟩ | hy)
    · let j : Finset.Iic (n+1) :=
        ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩
      refine ⟨j, ?_⟩
      have he := congrFun (restrict_append n a y) i
      change append n a y j = a i at he
      exact he.symm ▸ hi
    · refine ⟨⟨n+1, Finset.mem_Iic.mpr le_rfl⟩, ?_⟩
      change last (n+1) (append n a y) ∈ D
      simpa only [last_append] using hy

/-- The actual first-visit event on the whole grid trajectory. -/
def exitEvent (D : Set X) (n : ℕ) : Set (ℕ → X) := frestrictLe n ⁻¹' exitSet D n

omit [MeasurableSpace X] in
theorem mem_exitEvent (D : Set X) (n : ℕ) (a : ℕ → X) :
    a ∈ exitEvent D n ↔ ∃ i ≤ n, a i ∈ D := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.1, Finset.mem_Iic.mp i.2, hi⟩
  · rintro ⟨i, hi, hD⟩
    exact ⟨⟨i, Finset.mem_Iic.mpr hi⟩, hD⟩

theorem measurableSet_exitEvent (D : Set X) (hD : MeasurableSet D) (n : ℕ) :
    MeasurableSet (exitEvent D n) :=
  (measurable_frestrictLe n) (measurableSet_exitSet D hD n)

theorem law_exitEvent (K : Kernel X X) [IsMarkovKernel K] (x : X)
    (D : Set X) (hD : MeasurableSet D) (n : ℕ) :
    law K x (exitEvent D n) = prefixLaw K x n (exitSet D n) := by
  rw [← map_law_prefix K x n, Measure.map_apply (measurable_frestrictLe n)
    (measurableSet_exitSet D hD n)]
  rfl

/-- The deficit is evaluated at the first outside state if a visit has occurred,
and at the current state otherwise. -/
def stoppedDeficit (D : Set X) (d : X → ℝ≥0∞) :
    (n : ℕ) → Prefix X n → ℝ≥0∞
  | 0, a => d (last 0 a)
  | n+1, a => by
      classical
      exact if frestrictLe₂ (π := fun _ ↦ X) (Nat.le_succ n) a ∈ exitSet D n
        then stoppedDeficit D d n (frestrictLe₂ (π := fun _ ↦ X) (Nat.le_succ n) a)
        else d (last (n+1) a)

theorem measurable_stoppedDeficit (D : Set X) (hD : MeasurableSet D)
    (d : X → ℝ≥0∞) (hd : Measurable d) (n : ℕ) :
    Measurable (stoppedDeficit D d n) := by
  classical
  induction n with
  | zero => exact hd.comp (measurable_last 0)
  | succ n ih =>
    let r := frestrictLe₂ (π := fun _ ↦ X) (Nat.le_succ n)
    have hr := measurable_frestrictLe₂ (X := fun _ ↦ X) (Nat.le_succ n)
    exact Measurable.piecewise (hr (measurableSet_exitSet D hD n)) (ih.comp hr)
      (hd.comp (measurable_last (n+1)))

theorem stoppedDeficit_append (D : Set X) (d : X → ℝ≥0∞) (n : ℕ)
    (a : Prefix X n) (y : X) :
    stoppedDeficit D d (n+1) (append n a y) =
      @ite ℝ≥0∞ (a ∈ exitSet D n) (Classical.propDecidable _)
        (stoppedDeficit D d n a) (d y) := by
  classical
  simp only [stoppedDeficit, restrict_append, last_append]

omit [MeasurableSpace X] in
theorem stoppedDeficit_of_not_exited (D : Set X) (d : X → ℝ≥0∞) (n : ℕ)
    (a : Prefix X n) (ha : a ∉ exitSet D n) :
    stoppedDeficit D d n a = d (last n a) := by
  classical
  cases n with
  | zero => rfl
  | succ n =>
    have hpre : frestrictLe₂ (π := fun _ ↦ X) (Nat.le_succ n) a ∉ exitSet D n := by
      rintro ⟨i, hi⟩
      exact ha ⟨⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩, hi⟩
    simp only [stoppedDeficit, ite_eq_right hpre]

omit [MeasurableSpace X] in
theorem threshold_le_stoppedDeficit (D : Set X) (d : X → ℝ≥0∞) (c : ℝ≥0∞)
    (hc : ∀ y ∈ D, c ≤ d y) (n : ℕ) (a : Prefix X n) (ha : a ∈ exitSet D n) :
    c ≤ stoppedDeficit D d n a := by
  classical
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := ha
    have he : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ :=
      Subtype.ext (Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2))
    subst i
    exact hc _ hi
  | succ n ih =>
    let r := frestrictLe₂ (π := fun _ ↦ X) (Nat.le_succ n)
    by_cases hr : r a ∈ exitSet D n
    · change c ≤ if r a ∈ exitSet D n then stoppedDeficit D d n (r a) else d (last (n+1) a)
      rw [ite_eq_left hr]
      exact ih (r a) hr
    · obtain ⟨i, hi⟩ := ha
      have hni : n < i.1 := by
        by_contra! h
        exact hr ⟨⟨i.1, Finset.mem_Iic.mpr h⟩, hi⟩
      have he : i = ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩ :=
        Subtype.ext (le_antisymm (Finset.mem_Iic.mp i.2) (Nat.succ_le_of_lt hni))
      subst i
      change c ≤ if r a ∈ exitSet D n then stoppedDeficit D d n (r a) else d (last (n+1) a)
      rw [ite_eq_right hr]
      exact hc _ hi

/-- The stopped expected deficit increases by at most the uniform one-step bound. -/
theorem lintegral_stoppedDeficit_le (K : Kernel X X) [IsMarkovKernel K] (x : X)
    (D : Set X) (hD : MeasurableSet D) (d : X → ℝ≥0∞) (hd : Measurable d)
    (b : ℝ≥0∞) (hdrift : ∀ z, (∫⁻ y, d y ∂K z) ≤ d z + b) (n : ℕ) :
    (∫⁻ a, stoppedDeficit D d n a ∂prefixLaw K x n) ≤ d x + n • b := by
  classical
  induction n with
  | zero =>
    rw [lintegral_prefix_zero K x (measurable_stoppedDeficit D hD d hd 0)]
    simp [stoppedDeficit, last]
  | succ n ih =>
    rw [lintegral_prefix_succ K x n (measurable_stoppedDeficit D hD d hd (n+1))]
    calc
      _ ≤ ∫⁻ a, stoppedDeficit D d n a + b ∂prefixLaw K x n := by
        apply lintegral_mono
        intro a
        by_cases ha : a ∈ exitSet D n
        · simpa only [stoppedDeficit_append, ite_eq_left ha, lintegral_const, measure_univ,
            mul_one] using le_self_add (a := stoppedDeficit D d n a) (b := b)
        · simpa only [stoppedDeficit_append, ite_eq_right ha,
            stoppedDeficit_of_not_exited D d n a ha] using hdrift (last n a)
      _ = (∫⁻ a, stoppedDeficit D d n a ∂prefixLaw K x n) + b := by
        rw [lintegral_add_right _ measurable_const]
        simp
      _ ≤ d x + (n+1) • b := by
        rw [succ_nsmul, ← add_assoc]
        exact add_le_add_left ih b

/-- A positive deficit threshold on the outside set bounds the first-exit probability. -/
theorem mul_law_exitEvent_le (K : Kernel X X) [IsMarkovKernel K] (x : X)
    (D : Set X) (hD : MeasurableSet D) (d : X → ℝ≥0∞) (hd : Measurable d)
    (b c : ℝ≥0∞) (hdrift : ∀ z, (∫⁻ y, d y ∂K z) ≤ d z+b) (hc : ∀ y ∈ D, c ≤ d y)
    (n : ℕ) : c * law K x (exitEvent D n) ≤ d x+n • b := by
  classical
  rw [law_exitEvent K x D hD n, ← lintegral_indicator_const (measurableSet_exitSet D hD n)]
  exact (lintegral_mono fun a ↦ by
    by_cases ha : a ∈ exitSet D n
    · rw [indicator_of_mem ha]
      exact threshold_le_stoppedDeficit D d c hc n a ha
    · rw [indicator_of_notMem ha]
      exact zero_le).trans (lintegral_stoppedDeficit_le K x D hD d hd b hdrift n)

end BCCK.DiscreteGridFirstExit
