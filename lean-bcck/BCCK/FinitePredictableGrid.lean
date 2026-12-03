module
public import BCCK.GivenGaussianGrid
public import PAM.CommonTimeRefinement

/-! # Exact common time grid for finite predictable rectangles -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace BCCK.FinitePredictableGrid

/-- A finite sorted grid can stop at the actual horizon and extend monotonically afterward. -/
theorem exists_grid (S : Finset ℝ≥0) (T : ℝ≥0) (hS : ∀ s ∈ S, s ≤ T) :
    ∃ (n : ℕ) (t : ℕ → ℝ≥0), Monotone t ∧ StrictMonoOn t (Iic n) ∧
      t 0 = 0 ∧ t n = T ∧ ∀ s ∈ S, ∃ k ≤ n, t k = s := by
  classical
  obtain ⟨m,g,hg,hgS⟩ := PAM.CommonTimeRefinement.exists_grid (insert 0 (insert T S))
  obtain ⟨n,hn,hT⟩ := hgS T (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨i,hi,h0⟩ := hgS 0 (Finset.mem_insert_self _ _)
  let t (k : ℕ) := g (min k n)
  have hm : ∀ k, min k n ≤ m := fun k ↦ (min_le_right k n).trans hn
  refine ⟨n,t,fun k l hkl ↦ hg.monotoneOn (hm k) (hm l) (min_le_min_right n hkl),?_,?_,?_,?_⟩
  · intro k hk l hl hkl
    change k ≤ n at hk
    change l ≤ n at hl
    simpa only [t,min_eq_left hk,min_eq_left hl] using hg (hk.trans hn) (hl.trans hn) hkl
  · have hz := hg.monotoneOn (Nat.zero_le m) hi (Nat.zero_le i)
    rw [h0] at hz
    simp only [t,zero_min]
    exact le_antisymm hz bot_le
  · simpa only [t,min_self] using hT
  · intro s hs
    obtain ⟨k,hk,he⟩ := hgS s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs))
    have hkn : k ≤ n := (hg.le_iff_le hk hn).mp (he ▸ hT ▸ hS s hs)
    exact ⟨k,hkn,by simpa only [t,min_eq_left hkn] using he⟩

variable {Ω H I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [Fintype I]
  (a b : I → ℝ≥0) (A : I → Set Ω) (v : I → H) (t : ℕ → ℝ≥0)

/-- The finite past selector explicitly records active rectangles on each common-grid cell. -/
def selector (k : ℕ) (ω : Ω) (i : I) : Bool := by
  classical
  exact decide ((a i ≤ t k ∧ t (k+1) ≤ b i) ∧ ω ∈ A i)

/-- A finite mask indexes the literal sum of all chosen Hilbert vectors. -/
def direction (w : I → Bool) : H := ∑ i : I, if w i then v i else 0

omit [Fintype I] in
/-- A selector is measurable in the actual cell's past. -/
theorem measurable_selector (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hA : ∀ i, MeasurableSet[ℱ (a i)] (A i)) (k : ℕ) :
    Measurable[ℱ (t k)] (selector a b A t k) := by
  classical
  let : MeasurableSpace Ω := ℱ (t k)
  change Measurable (selector a b A t k)
  apply Measurable.of_eval
  intro i
  by_cases hi : a i ≤ t k ∧ t (k+1) ≤ b i
  · have hAi := ℱ.mono hi.1 _ (hA i)
    have he : (fun ω ↦ selector a b A t k ω i) =
        (fun ω ↦ if ω ∈ A i then true else false) := by
      funext ω
      by_cases hω : ω ∈ A i <;> simp [selector, hi, hω]
    rw [he]
    exact measurable_const.ite hAi measurable_const
  · simpa only [selector,hi,false_and,decide_false] using
      (measurable_const (a := false) : Measurable[ℱ (t k)] (fun _ : Ω ↦ false))

/-- The actual physical sum of predictable rectangles. -/
def field (s : ℝ≥0) (ω : Ω) : H := by
  classical
  exact ∑ i : I, if s ∈ Ioc (a i) (b i) ∧ ω ∈ A i then v i else 0

omit [MeasurableSpace Ω] in
/-- On each genuine cell the elementary field is the fixed finite selector's value. -/
theorem field_eq_cell {n k : ℕ} (ht : StrictMonoOn t (Iic n)) (hk : k < n)
    (ha : ∀ i, ∃ l ≤ n, t l = a i) (hb : ∀ i, ∃ l ≤ n, t l = b i)
    (s : ℝ≥0) (hs : s ∈ Ioc (t k) (t (k+1))) (ω : Ω) :
    field a b A v s ω = direction v (selector a b A t k ω) := by
  classical
  unfold field direction
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨j,hj,haj⟩ := ha i
  obtain ⟨l,hl,hbl⟩ := hb i
  have hk0 : k ≤ n := le_of_lt hk
  have hk1 : k+1 ≤ n := hk
  have hStart : a i < s ↔ a i ≤ t k := by
    constructor
    · intro h
      by_contra! h'
      have hklt := (ht.lt_iff_lt hk0 hj).mp (by rwa [haj])
      have hk1j : k+1 ≤ j := hklt
      have htj := ht.monotoneOn hk1 hj hk1j
      exact (not_lt_of_ge (hs.2.trans (haj ▸ htj))) h
    · exact fun h ↦ h.trans_lt hs.1
  have hEnd : s ≤ b i ↔ t (k+1) ≤ b i := by
    constructor
    · intro h
      by_contra! h'
      have hlk := (ht.lt_iff_lt hl hk1).mp (by rwa [hbl])
      have hlk' : l ≤ k := Nat.le_of_lt_succ hlk
      have htlk := ht.monotoneOn hl hk0 hlk'
      exact (not_lt_of_ge (h.trans (hbl ▸ htlk))) hs.1
    · exact fun h ↦ hs.2.trans h
  simp only [mem_Ioc,hStart,hEnd,selector, decide_eq_true_eq]

end BCCK.FinitePredictableGrid
