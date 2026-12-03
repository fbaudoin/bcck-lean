module

public import BCCK.GasketCompactSet
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card

/-! # The dyadic interval in Barlow's homogeneous nested-fractal class -/

@[expose] public section
open Set Function TopologicalSpace
open scoped NNReal
noncomputable section

namespace BCCK.NestedInterval

/-- The two literal similarities of the real line. -/
def map (i : Bool) (x : ℝ) : ℝ := (x + if i then 1 else 0) / 2

def attractor : Set ℝ := Icc 0 1

def endpoints : Set ℝ := {0, 1}

theorem map_dist (i : Bool) (x y : ℝ) : dist (map i x) (map i y) = (1/2) * dist x y := by
  rw [Real.dist_eq, Real.dist_eq]
  have h : map i x - map i y = (1/2) * (x-y) := by unfold map; ring
  rw [h, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

theorem map_injective (i : Bool) : Injective (map i) := by
  intro x y h
  change (x + _) / 2 = (y + _) / 2 at h
  linarith

theorem map_surjective (i : Bool) : Surjective (map i) := by
  intro x
  refine ⟨2*x - (if i then 1 else 0), ?_⟩
  unfold map
  ring

theorem map_lipschitz (i : Bool) : LipschitzWith (1/2:ℝ≥0) (map i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using (map_dist i x y).le

private theorem map_mem_attractor (i : Bool) {x : ℝ} (hx : x ∈ attractor) : map i x ∈ attractor := by
  have hl : 0 ≤ x := hx.1
  have hu : x ≤ 1 := hx.2
  cases i <;> simp only [map, attractor, mem_Icc, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

/-- The literal interval is compact, connected, and fixed by the two images. -/
theorem invariant_attractor :
    IsCompact attractor ∧ IsConnected attractor ∧
      map false '' attractor ∪ map true '' attractor = attractor := by
  refine ⟨isCompact_Icc, isConnected_Icc (by norm_num), ?_⟩
  ext x
  constructor
  · rintro (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩) <;> exact map_mem_attractor _ hy
  · intro hx
    have hl : 0 ≤ x := hx.1
    have hu : x ≤ 1 := hx.2
    by_cases h : x ≤ 1/2
    · exact Or.inl ⟨2*x, ⟨by linarith, by linarith⟩, by simp [map]⟩
    · exact Or.inr ⟨2*x-1, ⟨by linarith, by linarith⟩, by simp [map]⟩

private def imageCompact (i : Bool) (K : NonemptyCompacts ℝ) : NonemptyCompacts ℝ :=
  K.map (map i) (map_lipschitz i).continuous

private theorem imageCompact_lipschitz (i : Bool) :
    LipschitzWith (1/2:ℝ≥0) (imageCompact i) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NonemptyCompacts.dist_eq, NonemptyCompacts.dist_eq]
  change Metric.hausdorffDist (map i '' (s : Set ℝ)) (map i '' (t : Set ℝ)) ≤ _
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (by positivity) Metric.hausdorffDist_nonneg)
  · rintro _ ⟨x,hxs,rfl⟩
    obtain ⟨y,hyt,he⟩ := t.isCompact.exists_infDist_eq_dist t.nonempty x
    exact ⟨map i y,mem_image_of_mem _ hyt,
      (map_lipschitz i).dist_le_mul x y |>.trans (mul_le_mul_of_nonneg_left
        (he.symm ▸ Metric.infDist_le_hausdorffDist_of_mem hxs
          (edist_ne_top s t)) (by positivity))⟩
  · rintro _ ⟨x,hxt,rfl⟩
    obtain ⟨y,hys,he⟩ := s.isCompact.exists_infDist_eq_dist s.nonempty x
    refine ⟨map i y,mem_image_of_mem _ hys,?_⟩
    have hle : dist x y ≤ Metric.hausdorffDist (s : Set ℝ) (t : Set ℝ) := by
      rw [← he, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hxt (edist_ne_top t s)
    exact (map_lipschitz i).dist_le_mul x y |>.trans
      (mul_le_mul_of_nonneg_left hle (by positivity))

/-- The associated nonempty compact attractor is unique. -/
theorem unique_attractor (F : Set ℝ) (hF : IsCompact F) (hne : F.Nonempty)
    (h : map false '' F ∪ map true '' F = F) : F = attractor := by
  let f (K : NonemptyCompacts ℝ) := imageCompact false K ⊔ imageCompact true K
  have hc : ContractingWith (1/2:ℝ≥0) f := by
    refine ⟨by norm_num, ?_⟩
    simpa only [one_mul, max_self, Function.comp_def] using
      NonemptyCompacts.lipschitz_sup.comp
        ((imageCompact_lipschitz false).prodMk (imageCompact_lipschitz true))
  let K : NonemptyCompacts ℝ := ⟨⟨F,hF⟩,hne⟩
  let A : NonemptyCompacts ℝ := ⟨⟨attractor,invariant_attractor.1⟩,
    ⟨0, by exact ⟨le_rfl,by norm_num⟩⟩⟩
  have hK : IsFixedPt f K := NonemptyCompacts.ext h
  have hA : IsFixedPt f A := NonemptyCompacts.ext invariant_attractor.2.2
  exact congrArg (fun s : NonemptyCompacts ℝ ↦ (s : Set ℝ)) (hc.fixedPoint_unique' hK hA)

/-- The open interval witnesses the open set condition. -/
theorem open_set_condition :
    ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
      (∀ i, map i '' U ⊆ U) ∧
      ∀ i j : Bool, i ≠ j → Disjoint (map i '' U) (map j '' U) := by
  refine ⟨Ioo 0 1, isOpen_Ioo, ⟨1/2,by constructor <;> norm_num⟩, ?_, ?_⟩
  · rintro i _ ⟨x,⟨hx₀,hx₁⟩,rfl⟩
    cases i <;> simp only [map, mem_Ioo, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x,⟨hx₀,hx₁⟩,rfl⟩ ⟨y,⟨hy₀,hy₁⟩,he⟩
    cases i <;> cases j <;> simp [map] at hij he <;> linarith

def fixed : Set ℝ := {x | ∃ i : Bool, map i x = x}

def essential : Set ℝ :=
  {x | x ∈ fixed ∧ ∃ y ∈ fixed, ∃ i j : Bool, i ≠ j ∧ map i x = map j y}

theorem fixed_eq_endpoints : fixed = endpoints := by
  ext x
  change (∃ i : Bool, map i x = x) ↔ x = 0 ∨ x = 1
  constructor
  · rintro ⟨i,hi⟩
    cases i <;> simp [map] at hi
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact ⟨false, by norm_num [map]⟩
    · exact ⟨true, by norm_num [map]⟩

/-- Both fixed points meet the essential fixed-point definition literally. -/
theorem essential_eq_endpoints : essential = endpoints := by
  ext x
  constructor
  · intro hx
    exact fixed_eq_endpoints ▸ hx.1
  · intro hx
    have hx' : x = 0 ∨ x = 1 := hx
    rcases hx' with rfl | rfl
    · exact ⟨by rw [fixed_eq_endpoints]; simp [endpoints], 1,
        by rw [fixed_eq_endpoints]; simp [endpoints], true, false, by decide, by norm_num [map]⟩
    · exact ⟨by rw [fixed_eq_endpoints]; simp [endpoints], 0,
        by rw [fixed_eq_endpoints]; simp [endpoints], false, true, by decide, by norm_num [map]⟩

theorem essential_ncard : essential.ncard = 2 := by
  rw [essential_eq_endpoints, endpoints, Set.ncard_pair (by norm_num : (0:ℝ) ≠ 1)]

def word : List Bool → ℝ → ℝ
  | [], x => x
  | i :: w, x => map i (word w x)

def complex (w : List Bool) : Set ℝ := word w '' attractor

def cell (w : List Bool) : Set ℝ := word w '' essential

private theorem complex_cons (i : Bool) (w : List Bool) :
    complex (i::w) = map i '' complex w := by rw [complex, complex, Set.image_image]; rfl

private theorem cell_cons (i : Bool) (w : List Bool) :
    cell (i::w) = map i '' cell w := by rw [cell, cell, Set.image_image]; rfl

private theorem cell_subset_complex (w : List Bool) : cell w ⊆ complex w := by
  apply Set.image_mono
  rw [essential_eq_endpoints]
  intro x hx
  change x = 0 ∨ x = 1 at hx
  rcases hx with rfl | rfl <;> norm_num [attractor]

private theorem complex_subset (w : List Bool) : complex w ⊆ attractor := by
  induction w with
  | nil => simp [complex, word]
  | cons i w ih =>
    rw [complex_cons]
    rintro _ ⟨y,hy,rfl⟩
    exact map_mem_attractor i (ih hy)

private theorem midpoint_mem_first_cell (i : Bool) : (1/2:ℝ) ∈ cell [i] := by
  cases i
  · exact ⟨1, by rw [essential_eq_endpoints]; simp [endpoints], by norm_num [word,map]⟩
  · exact ⟨0, by rw [essential_eq_endpoints]; simp [endpoints], by norm_num [word,map]⟩

/-- Barlow A1 holds as an explicit first-level chain. -/
theorem first_cell_chain (i j : Bool) :
    ([i,j] : List Bool).IsChain (fun k l ↦ (cell [k] ∩ cell [l]).Nonempty) :=
  List.IsChain.cons_cons ⟨1/2, midpoint_mem_first_cell i, midpoint_mem_first_cell j⟩
    (List.IsChain.singleton j)

private theorem reflect_map (i : Bool) (x : ℝ) :
    1 - map i x = map (!i) (1-x) := by
  cases i <;> simp [map] <;> ring

private theorem reflect_word (w : List Bool) (x : ℝ) :
    1 - word w x = word (w.map Bool.not) (1-x) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [word, List.map_cons, word, reflect_map, ih]

private theorem reflect_essential : (fun x : ℝ ↦ 1-x) '' essential = essential := by
  rw [essential_eq_endpoints]
  ext x
  change (∃ y, (y = 0 ∨ y = 1) ∧ 1-y = x) ↔ x = 0 ∨ x = 1
  constructor
  · rintro ⟨y,(rfl | rfl),rfl⟩ <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inr rfl, by norm_num⟩
    · exact ⟨0, Or.inl rfl, by norm_num⟩

/-- Barlow A2 in dimension one. The only bisector of distinct essential
fixed points reflects about the midpoint, complementing each binary digit. -/
theorem reflection_sends_cell (w : List Bool) :
    (fun x : ℝ ↦ 1-x) '' cell w = cell (w.map Bool.not) := by
  change (fun x : ℝ ↦ 1-x) '' (word w '' essential) = word (w.map Bool.not) '' essential
  rw [Set.image_image]
  simp only [reflect_word]
  exact (Set.image_image _ _ _).symm.trans (congrArg (Set.image (word (w.map Bool.not)))
    reflect_essential)

/-- The literal bisector reflection of any distinct essential fixed points
takes each cell to a cell at the same depth. -/
theorem reflection_at_essential (x y : ℝ) (hx : x ∈ essential) (hy : y ∈ essential)
    (hne : x ≠ y) (w : List Bool) :
    ∃ v : List Bool, v.length = w.length ∧ (fun z ↦ x+y-z) '' cell w = cell v := by
  rw [essential_eq_endpoints] at hx hy
  change x = 0 ∨ x = 1 at hx
  change y = 0 ∨ y = 1 at hy
  have h : x+y = 1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  exact ⟨w.map Bool.not, List.length_map Bool.not, by simpa only [h] using reflection_sends_cell w⟩

private theorem endpoint_of_complex {x : ℝ} (hx : x ∈ endpoints) (w : List Bool)
    (hw : x ∈ complex w) : x ∈ cell w := by
  induction w generalizing x with
  | nil =>
    exact ⟨x, by rwa [essential_eq_endpoints], rfl⟩
  | cons i w ih =>
    rw [complex_cons] at hw
    rw [cell_cons]
    obtain ⟨y, hy, rfl⟩ := hw
    have hY : y ∈ attractor := complex_subset w hy
    have hy₀ : 0 ≤ y := hY.1
    have hy₁ : y ≤ 1 := hY.2
    refine ⟨y, ih ?_ hy, rfl⟩
    change y = 0 ∨ y = 1
    change map i y = 0 ∨ map i y = 1 at hx
    cases i <;> simp [map] at hx
    · rcases hx with h | h
      · exact Or.inl (by linarith)
      · linarith
    · rcases hx with h | h
      · linarith
      · exact Or.inr (by linarith)

private theorem distinct_first {i j : Bool} (hij : i ≠ j) {a b : ℝ}
    (ha : a ∈ attractor) (hb : b ∈ attractor) (he : map i a = map j b) :
    a ∈ endpoints ∧ b ∈ endpoints := by
  have ha₀ : 0 ≤ a := ha.1
  have ha₁ : a ≤ 1 := ha.2
  have hb₀ : 0 ≤ b := hb.1
  have hb₁ : b ≤ 1 := hb.2
  change (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1)
  cases i <;> cases j <;> simp [map] at hij he
  · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
  · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩

/-- Barlow A3 for all distinct words at the same depth. -/
theorem nesting (w v : List Bool) (hlen : w.length = v.length) (hne : w ≠ v) :
    complex w ∩ complex v = cell w ∩ cell v := by
  refine le_antisymm ?_ (inter_subset_inter (cell_subset_complex w) (cell_subset_complex v))
  induction w generalizing v with
  | nil =>
    have h : v = [] := List.length_eq_zero_iff.mp hlen.symm
    exact (hne h.symm).elim
  | cons i w ih =>
    cases v with
    | nil => simp at hlen
    | cons j v =>
      have hlen' : w.length = v.length := by simpa using hlen
      rw [complex_cons, complex_cons, cell_cons, cell_cons]
      rintro x ⟨⟨a,ha,hax⟩,⟨b,hb,hbx⟩⟩
      have he := hax.trans hbx.symm
      by_cases hij : i = j
      · subst j
        have hab : a = b := map_injective i he
        subst b
        have hwv : w ≠ v := fun hv ↦ hne (congrArg (List.cons i) hv)
        obtain ⟨h₁,h₂⟩ := ih v hlen' hwv ⟨ha,hb⟩
        exact ⟨⟨a,h₁,hax⟩,⟨a,h₂,hbx⟩⟩
      · obtain ⟨ha',hb'⟩ := distinct_first hij (complex_subset w ha) (complex_subset v hb) he
        exact ⟨⟨a,endpoint_of_complex ha' w ha,hax⟩,⟨b,endpoint_of_complex hb' v hb,hbx⟩⟩

/-- The trace of the two unit-conductance edges has one half of the
single unit-edge energy. The minimum occurs at the midpoint value. -/
theorem two_edge_trace (a b : ℝ) :
    IsLeast (Set.range (fun m : ℝ ↦ (a-m)^2+(m-b)^2)) ((a-b)^2/2) := by
  refine ⟨⟨(a+b)/2, by ring⟩, ?_⟩
  rintro _ ⟨m,rfl⟩
  change (a-b)^2/2 ≤ (a-m)^2+(m-b)^2
  nlinarith [sq_nonneg (2*m-a-b)]

/-- The expanding dyadic interval is the closed half-line. -/
theorem blowup :
    (⋃ n : ℕ, (fun x : ℝ ↦ (2:ℝ)^n*x) '' attractor) = Ici (0:ℝ) := by
  ext x
  simp only [mem_iUnion, mem_Ici, mem_image]
  constructor
  · rintro ⟨n,y,hy,rfl⟩
    exact mul_nonneg (by positivity) hy.1
  · intro hx
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ)<2)
    have hp : 0 < (2:ℝ)^n := by positivity
    refine ⟨n, x/(2:ℝ)^n, ⟨div_nonneg hx hp.le,(div_le_one hp).mpr hn.le⟩, ?_⟩
    rw [mul_comm, div_mul_cancel₀ _ hp.ne']

end BCCK.NestedInterval
