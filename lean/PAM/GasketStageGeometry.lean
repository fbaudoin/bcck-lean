module

public import PAM.InfiniteGasketGraph

/-! # Exact intersections and vertex counts of the actual finite gasket stages

The three copies meet at three different single vertices. Counting those
actual intersections gives the original finite-stage vertex cardinality.
No graph-ball volume or resistance estimate is assumed.
-/

@[expose] public section
open scoped Classical BigOperators
noncomputable section
namespace PAM.GasketStageGeometry
open GasketFiniteCells

def shift₁ (n : ℕ) : Point := (2 ^ n : ℤ) • e₁
def shift₂ (n : ℕ) : Point := (2 ^ n : ℤ) • e₂

def copy (n : ℕ) (v : Point) : Finset Point :=
  (vertices n).image (fun x ↦ v + x)

@[simp] theorem mem_copy (n : ℕ) (v x : Point) :
    x ∈ copy n v ↔ ∃ y ∈ vertices n, v + y = x := Finset.mem_image

theorem vertices_succ (n : ℕ) :
    vertices (n + 1) = vertices n ∪ copy n (shift₁ n) ∪ copy n (shift₂ n) := by
  ext x
  simp only [mem_vertices_succ, Finset.mem_union, mem_copy, shift₁, shift₂]
  exact or_assoc.symm

/-- The lower and right copies meet at their actual common corner. -/
theorem inter_first (n : ℕ) :
    vertices n ∩ copy n (shift₁ n) = {shift₁ n} := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hcopy⟩
    obtain ⟨y, hy, rfl⟩ := (mem_copy n _ _).mp hcopy
    have hx' := vertex_bounds hx
    have hy' := vertex_bounds hy
    apply Prod.ext <;> simp [shift₁, e₁] at * <;>
      omega
  · rintro rfl
    exact ⟨(extreme_vertices n).1,
      (mem_copy n _ _).mpr ⟨0, zero_mem_vertices n, add_zero _⟩⟩

/-- The lower and upper copies meet at their actual common corner. -/
theorem inter_second (n : ℕ) :
    vertices n ∩ copy n (shift₂ n) = {shift₂ n} := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hcopy⟩
    obtain ⟨y, hy, rfl⟩ := (mem_copy n _ _).mp hcopy
    have hx' := vertex_bounds hx
    have hy' := vertex_bounds hy
    apply Prod.ext <;> simp [shift₂, e₂] at * <;>
      omega
  · rintro rfl
    exact ⟨(extreme_vertices n).2,
      (mem_copy n _ _).mpr ⟨0, zero_mem_vertices n, add_zero _⟩⟩

/-- The two translated copies have exactly their remaining shared corner. -/
theorem inter_translated (n : ℕ) :
    copy n (shift₁ n) ∩ copy n (shift₂ n) = {shift₁ n + shift₂ n} := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hcopy₁, hcopy₂⟩
    obtain ⟨y, hy, rfl⟩ := (mem_copy n _ _).mp hcopy₁
    obtain ⟨z, hz, he⟩ := (mem_copy n _ _).mp hcopy₂
    have hy' := vertex_bounds hy
    have hz' := vertex_bounds hz
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    apply Prod.ext <;> simp [shift₁, shift₂, e₁, e₂] at * <;>
      omega
  · rintro rfl
    exact ⟨(mem_copy n _ _).mpr ⟨_, (extreme_vertices n).2, rfl⟩,
      (mem_copy n _ _).mpr ⟨_, (extreme_vertices n).1, add_comm _ _⟩⟩

/-- Each actual translate has the full original vertex count. -/
theorem card_copy (n : ℕ) (v : Point) : (copy n v).card = (vertices n).card :=
  Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)

/-- The exact recurrence subtracts the three distinct shared vertices. -/
theorem card_recurrence (n : ℕ) : (vertices (n + 1)).card + 3 = 3 * (vertices n).card := by
  have h₀ := Finset.card_union_add_card_inter (vertices n) (copy n (shift₁ n))
  have h₁ := Finset.card_union_add_card_inter
    (vertices n ∪ copy n (shift₁ n)) (copy n (shift₂ n))
  have hn : shift₂ n ≠ shift₁ n + shift₂ n := by
    intro he
    have h : (0 : ℤ) = 2 ^ n := by
      simpa [shift₁, shift₂, e₁, e₂] using congrArg Prod.fst he
    have hp : (0 : ℤ) < 2 ^ n := pow_pos (by norm_num) _
    omega
  rw [inter_first, Finset.card_singleton, card_copy] at h₀
  rw [Finset.union_inter_distrib_right, inter_second, inter_translated,
    Finset.singleton_union] at h₁
  have hc : ({shift₂ n, shift₁ n + shift₂ n} : Finset Point).card = 2 := by simp [hn]
  rw [hc, card_copy] at h₁
  rw [vertices_succ]
  omega

/-- The actual finite-stage cardinality, stated without natural-number division. -/
theorem two_mul_card (n : ℕ) : 2 * (vertices n).card = 3 ^ (n + 1) + 3 := by
  induction n with
  | zero =>
    norm_num [vertices, cells, corners, e₁, e₂,
      show (0 : Point) = ((0 : ℤ), (0 : ℤ)) from rfl]
    decide
  | succ n ih =>
    have hr := card_recurrence n
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ]
    omega

end PAM.GasketStageGeometry
