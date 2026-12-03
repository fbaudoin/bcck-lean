module

public import PAM.PicardFirstWiener
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Preorder.Finite

/-!
# Literal chronological heat-chain coefficients

These deterministic coefficients are defined from the original physical heat
kernel, before applying any multiple-integral map. The latest-time recursion
and full target-mass factors are explicit. No chaos membership or identification
with a Picard random variable is assumed in this module.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.PicardLiteralKernel

variable {V : Type*} (G : LocallyFiniteGraph.WeightedGraph V)

/-- The unsymmetrized literal `q` heat chain, defined by its latest-time recursion. -/
def qAmplitude (β : ℝ) (f : G.Bounded) :
    (n : ℕ) → (Fin n → ℝ≥0) → (Fin n → V) → ℝ≥0 → V → ℝ
  | 0, _, _, t, x => (G.boundedHeatOperator t f x).re
  | n + 1, s, y, t, x =>
    β * G.heatKernel ((t : ℝ) - s (Fin.last n)) x (y (Fin.last n)) *
      qAmplitude β f n (fun i ↦ s i.castSucc) (fun i ↦ y i.castSucc)
        (s (Fin.last n)) (y (Fin.last n))

/-- The same literal heat chain in coordinate-noise variables `π=q·mass`. -/
def physicalAmplitude (β : ℝ) (f : G.Bounded) :
    (n : ℕ) → (Fin n → ℝ≥0) → (Fin n → V) → ℝ≥0 → V → ℝ
  | 0, _, _, t, x => (G.boundedHeatOperator t f x).re
  | n + 1, s, y, t, x =>
    β * G.heatTransitionKernel ((t : ℝ) - s (Fin.last n)) x (y (Fin.last n)) *
      physicalAmplitude β f n (fun i ↦ s i.castSucc) (fun i ↦ y i.castSucc)
        (s (Fin.last n)) (y (Fin.last n))

/-- The physical coordinate coefficient contains exactly one original mass for
 each chronological integration vertex. -/
theorem physicalAmplitude_eq_mass_mul (β : ℝ) (f : G.Bounded) (n : ℕ)
    (s : Fin n → ℝ≥0) (y : Fin n → V) (t : ℝ≥0) (x : V) :
    physicalAmplitude G β f n s y t x =
      (∏ i, G.mass (y i)) * qAmplitude G β f n s y t x := by
  induction n generalizing t x with
  | zero => simp [physicalAmplitude, qAmplitude]
  | succ n ih =>
    rw [physicalAmplitude, qAmplitude, ih, Fin.prod_univ_castSucc]
    simp only [LocallyFiniteGraph.WeightedGraph.heatTransitionKernel]
    ring

/-- The latest-time recursion is exactly the manuscript heat-chain product,
before the `1/n!` symmetric average. -/
theorem qAmplitude_succ_eq_product (β : ℝ) (f : G.Bounded) (n : ℕ)
    (s : Fin (n + 1) → ℝ≥0) (y : Fin (n + 1) → V) (t : ℝ≥0) (x : V) :
    qAmplitude G β f (n + 1) s y t x =
      β ^ (n + 1) * G.heatKernel ((t : ℝ) - s (Fin.last n)) x (y (Fin.last n)) *
        (G.boundedHeatOperator (s 0) f (y 0)).re *
          ∏ i : Fin n, G.heatKernel ((s i.succ : ℝ) - s i.castSucc)
            (y i.succ) (y i.castSucc) := by
  induction n generalizing t x with
  | zero => simp [qAmplitude]
  | succ n ih =>
    rw [qAmplitude, ih, Fin.prod_univ_castSucc, pow_succ]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero]
    ring

/-- For fixed physical vertices the literal heat chain is jointly continuous
in all finite time coordinates and in its terminal time. -/
theorem continuous_qAmplitude (β : ℝ) (f : G.Bounded) (n : ℕ)
    (y : Fin n → V) (x : V) :
    Continuous (fun p : (Fin n → ℝ≥0) × ℝ≥0 ↦ qAmplitude G β f n p.1 y p.2 x) := by
  induction n generalizing x with
  | zero =>
    exact Complex.continuous_re.comp
      (((lp.evalCLM ℂ (fun _ : V ↦ ℂ) ∞ x).continuous.comp
        (G.continuous_boundedHeatOperator_apply f)).comp continuous_snd)
  | succ n ih =>
    have hprefix : Continuous (fun p : (Fin (n + 1) → ℝ≥0) × ℝ≥0 ↦
        ((fun i : Fin n ↦ p.1 i.castSucc), p.1 (Fin.last n))) :=
      (continuous_pi (fun i ↦ (continuous_apply i.castSucc).comp continuous_fst)).prodMk
        ((continuous_apply (Fin.last n)).comp continuous_fst)
    have hlast : Continuous (fun p : (Fin (n + 1) → ℝ≥0) × ℝ≥0 ↦
        ((p.2 : ℝ) - p.1 (Fin.last n))) :=
      (NNReal.continuous_coe.comp continuous_snd).sub
        (NNReal.continuous_coe.comp ((continuous_apply (Fin.last n)).comp continuous_fst))
    exact (continuous_const.mul ((G.continuous_heatKernel x (y (Fin.last n))).comp hlast)).mul
      ((ih (fun i ↦ y i.castSucc) (y (Fin.last n))).comp hprefix)

/-- Full physical target masses do not alter time regularity of the literal chain. -/
theorem continuous_physicalAmplitude (β : ℝ) (f : G.Bounded) (n : ℕ)
    (y : Fin n → V) (x : V) :
    Continuous (fun p : (Fin n → ℝ≥0) × ℝ≥0 ↦ physicalAmplitude G β f n p.1 y p.2 x) := by
  apply Continuous.congr (continuous_const.mul (continuous_qAmplitude G β f n y x))
  intro p
  exact (physicalAmplitude_eq_mass_mul G β f n p.1 y p.2 x).symm

/-- The actual strict chronological time simplex, including a separately valid
scalar order zero on every vertex type. -/
def simplex (n : ℕ) (t : ℝ≥0) : Set (Fin n → ℝ≥0) :=
  {s | (∀ i, 0 < s i ∧ s i < t) ∧ StrictMono s}

/-- The strict simplex is a Borel set of actual finite time tuples. -/
theorem isOpen_simplex (n : ℕ) (t : ℝ≥0) : IsOpen (simplex n t) := by
  change IsOpen {s : Fin n → ℝ≥0 | (∀ i, 0 < s i ∧ s i < t) ∧ StrictMono s}
  have hfirst : IsOpen {s : Fin n → ℝ≥0 | ∀ i, 0 < s i ∧ s i < t} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i ↦ (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const))
  have hmono : IsOpen {s : Fin n → ℝ≥0 | StrictMono s} := by
    change IsOpen {s : Fin n → ℝ≥0 | ∀ i j, i < j → s i < s j}
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt (continuous_apply i) (continuous_apply j)
  exact hfirst.inter hmono

/-- Actual measurability of chronological support, including the scalar order zero. -/
theorem measurableSet_simplex (n : ℕ) (t : ℝ≥0) : MeasurableSet (simplex n t) :=
  (isOpen_simplex n t).measurableSet

/-- Membership in the actual simplex splits at the latest integration time. -/
theorem mem_simplex_succ_iff (n : ℕ) (t : ℝ≥0) (s : Fin (n + 1) → ℝ≥0) :
    s ∈ simplex (n + 1) t ↔
      (0 < s (Fin.last n) ∧ s (Fin.last n) < t) ∧
        (fun i : Fin n ↦ s i.castSucc) ∈ simplex n (s (Fin.last n)) := by
  constructor
  · rintro ⟨hbound, hmono⟩
    refine ⟨hbound _, ⟨?_, ?_⟩⟩
    · intro i
      exact ⟨(hbound i.castSucc).1, hmono (Fin.castSucc_lt_last i)⟩
    · exact hmono.comp Fin.strictMono_castSucc
  · rintro ⟨hlast, hbound, hmono⟩
    constructor
    · intro i
      refine Fin.lastCases hlast (fun j ↦ ?_) i
      exact ⟨(hbound j).1, (hbound j).2.trans hlast.2⟩
    · intro i j hij
      revert j
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · intro j hij
        exact False.elim ((not_lt_of_ge (Fin.le_last j)) hij)
      · intro j hij
        revert hij
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · intro _
          exact (hbound i).2
        · intro hij
          exact hmono (show i < j from hij)

/-- The literal ordered physical coefficient is zero outside its actual simplex. -/
def orderedPhysical (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) : (Fin n → ℝ≥0) → ℝ :=
  (simplex n t).indicator (fun s ↦ physicalAmplitude G β f n s y t x)

/-- The literal ordered manuscript `q` coefficient, without the `1/n!` average. -/
def orderedQ (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) : (Fin n → ℝ≥0) → ℝ :=
  (simplex n t).indicator (fun s ↦ qAmplitude G β f n s y t x)

/-- Original masses factor out of the actual supported ordered coefficient. -/
theorem orderedPhysical_eq_mass_mul (β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0) :
    orderedPhysical G β f n t x y s =
      (∏ i, G.mass (y i)) * orderedQ G β f n t x y s := by
  classical
  by_cases hs : s ∈ simplex n t
  · simp only [orderedPhysical, orderedQ, Set.indicator_of_mem hs]
    exact physicalAmplitude_eq_mass_mul G β f n s y t x
  · simp [orderedPhysical, orderedQ, hs]

/-- The literal supported manuscript coefficient is genuinely strongly
measurable in its actual finite tuple of integration times. -/
theorem stronglyMeasurable_orderedQ (β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) :
    StronglyMeasurable (orderedQ G β f n t x y) := by
  apply StronglyMeasurable.indicator _ (measurableSet_simplex n t)
  exact ((continuous_qAmplitude G β f n y x).comp
    (continuous_id.prodMk continuous_const)).stronglyMeasurable

/-- The original-mass supported coefficient has actual strong measurability. -/
theorem stronglyMeasurable_orderedPhysical (β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) :
    StronglyMeasurable (orderedPhysical G β f n t x y) := by
  apply StronglyMeasurable.indicator _ (measurableSet_simplex n t)
  exact ((continuous_physicalAmplitude G β f n y x).comp
    (continuous_id.prodMk continuous_const)).stronglyMeasurable

/-- The actual supported coordinate coefficient obeys the physical latest-time
recursion, with strict support proved rather than supplied. -/
theorem orderedPhysical_succ (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin (n + 1) → V) (s : Fin (n + 1) → ℝ≥0) :
    orderedPhysical G β f (n + 1) t x y s =
      if 0 < s (Fin.last n) ∧ s (Fin.last n) < t then
        β * G.heatTransitionKernel ((t : ℝ) - s (Fin.last n)) x (y (Fin.last n)) *
          orderedPhysical G β f n (s (Fin.last n)) (y (Fin.last n))
            (fun i ↦ y i.castSucc) (fun i ↦ s i.castSucc)
      else 0 := by
  classical
  by_cases hl : 0 < s (Fin.last n) ∧ s (Fin.last n) < t
  · by_cases hp : (fun i : Fin n ↦ s i.castSucc) ∈ simplex n (s (Fin.last n))
    · have hs := (mem_simplex_succ_iff n t s).mpr ⟨hl, hp⟩
      simp only [orderedPhysical, Set.indicator_of_mem hs, Set.indicator_of_mem hp,
        physicalAmplitude, hl, true_and, ↓reduceIte]
    · have hs : s ∉ simplex (n + 1) t := fun h ↦ hp ((mem_simplex_succ_iff n t s).mp h).2
      simp only [orderedPhysical, Set.indicator_of_notMem hs, Set.indicator_of_notMem hp,
        hl, true_and, ↓reduceIte, mul_zero]
  · have hs : s ∉ simplex (n + 1) t := fun h ↦ hl ((mem_simplex_succ_iff n t s).mp h).1
    simp only [orderedPhysical, Set.indicator_of_notMem hs, hl, ↓reduceIte]

/-- The same actual supported recursion in the manuscript's original `q` variables. -/
theorem orderedQ_succ (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin (n + 1) → V) (s : Fin (n + 1) → ℝ≥0) :
    orderedQ G β f (n + 1) t x y s =
      if 0 < s (Fin.last n) ∧ s (Fin.last n) < t then
        β * G.heatKernel ((t : ℝ) - s (Fin.last n)) x (y (Fin.last n)) *
          orderedQ G β f n (s (Fin.last n)) (y (Fin.last n))
            (fun i ↦ y i.castSucc) (fun i ↦ s i.castSucc)
      else 0 := by
  classical
  by_cases hl : 0 < s (Fin.last n) ∧ s (Fin.last n) < t
  · by_cases hp : (fun i : Fin n ↦ s i.castSucc) ∈ simplex n (s (Fin.last n))
    · have hs := (mem_simplex_succ_iff n t s).mpr ⟨hl, hp⟩
      simp only [orderedQ, Set.indicator_of_mem hs, Set.indicator_of_mem hp,
        qAmplitude, hl, true_and, ↓reduceIte]
    · have hs : s ∉ simplex (n + 1) t := fun h ↦ hp ((mem_simplex_succ_iff n t s).mp h).2
      simp only [orderedQ, Set.indicator_of_notMem hs, Set.indicator_of_notMem hp,
        hl, true_and, ↓reduceIte, mul_zero]
  · have hs : s ∉ simplex (n + 1) t := fun h ↦ hl ((mem_simplex_succ_iff n t s).mp h).1
    simp only [orderedQ, Set.indicator_of_notMem hs, hl, ↓reduceIte]

/-- Literal scalar symmetrization, before assigning a Hilbert tensor class. -/
def symmetricQ (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0) : ℝ :=
  (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n),
    orderedQ G β f n t x (y ∘ p) (s ∘ p)

/-- A strictly increasing tuple can remain increasing under only the identity
permutation. This is finite chronology, not a probabilistic premise. -/
theorem permutation_eq_one_of_strictMono {n : ℕ} (s : Fin n → ℝ≥0)
    (hs : StrictMono s) (p : Equiv.Perm (Fin n)) (hp : StrictMono (s ∘ p)) : p = 1 := by
  have hm : StrictMono p := fun _ _ hij ↦ hs.lt_iff_lt.mp (hp hij)
  apply Equiv.ext
  intro i
  exact congrFun hm.eq_id i

/-- On the chronological simplex the symmetric scalar coefficient is exactly
`1/n!` times the literal heat chain, including scalar order zero. -/
theorem symmetricQ_of_mem_simplex (β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0)
    (hs : s ∈ simplex n t) :
    symmetricQ G β f n t x y s =
      (Nat.factorial n : ℝ)⁻¹ * qAmplitude G β f n s y t x := by
  classical
  unfold symmetricQ
  congr 1
  rw [Finset.sum_eq_single 1]
  · change (simplex n t).indicator (fun s ↦ qAmplitude G β f n s y t x) s = _
    exact Set.indicator_of_mem hs _
  · intro p _ hp
    apply Set.indicator_of_notMem
    intro hsp
    exact hp (permutation_eq_one_of_strictMono s hs.2 p hsp.2)
  · simp

/-- Simultaneously permuting time and vertex slots leaves the literal symmetric
coefficient unchanged, with its original `1/n!` normalization. -/
theorem symmetricQ_permutation (β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0)
    (p : Equiv.Perm (Fin n)) :
    symmetricQ G β f n t x (y ∘ p) (s ∘ p) = symmetricQ G β f n t x y s := by
  classical
  unfold symmetricQ
  congr 1
  change (∑ q : Equiv.Perm (Fin n), orderedQ G β f n t x
    (y ∘ (p * q : Equiv.Perm (Fin n))) (s ∘ (p * q : Equiv.Perm (Fin n)))) = _
  exact Equiv.sum_comp (Equiv.mulLeft p)
    (fun q ↦ orderedQ G β f n t x (y ∘ q) (s ∘ q))

/-- For any actual chronological sorting permutation the coefficient is
exactly the literal formula in `eq:chaos_kernel`; diagonal values are fixed
separately below rather than introducing an arbitrary sorting convention. -/
theorem symmetricQ_of_sorted (β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0)
    (p : Equiv.Perm (Fin n)) (hp : (s ∘ p) ∈ simplex n t) :
    symmetricQ G β f n t x y s =
      (Nat.factorial n : ℝ)⁻¹ * qAmplitude G β f n (s ∘ p) (y ∘ p) t x := by
  rw [← symmetricQ_permutation G β f n t x y s p]
  exact symmetricQ_of_mem_simplex G β f n t x (y ∘ p) (s ∘ p) hp

/-- The literal symmetric representative is zero on every equal-time diagonal. -/
theorem symmetricQ_eq_zero_of_not_injective (β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0)
    (hs : ¬ Function.Injective s) : symmetricQ G β f n t x y s = 0 := by
  classical
  unfold symmetricQ
  rw [Finset.sum_eq_zero, mul_zero]
  intro p _
  apply Set.indicator_of_notMem
  intro hsp
  apply hs
  intro i j hij
  have he : p.symm i = p.symm j := hsp.2.injective (by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hij)
  exact p.symm.injective he

/-- Finite symmetrization preserves genuine strong measurability of the literal
coefficient; no measurable vertex space or spatial countability is needed. -/
theorem stronglyMeasurable_symmetricQ (β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) :
    StronglyMeasurable (fun s ↦ symmetricQ G β f n t x y s) := by
  classical
  apply StronglyMeasurable.const_mul
  apply Finset.stronglyMeasurable_fun_sum
  intro p _
  exact (stronglyMeasurable_orderedQ G β f n t x (y ∘ p)).comp_measurable
    (continuous_pi (fun i ↦ continuous_apply (p i))).measurable

end PAM.PicardLiteralKernel
