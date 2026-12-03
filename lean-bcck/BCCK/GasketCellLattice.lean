module
public import BCCK.GasketSpatialCovers
public import BCCK.GasketBarycentric

/-! # Exact integer coordinates of the finite gasket cells -/

@[expose] public section
open scoped NNReal
noncomputable section

namespace BCCK.GasketCellLattice
open GasketCompactSet GasketAddresses GasketBarycentric GasketSpatialCovers GasketDilationSpace

def bit (j i : Fin 3) : ℕ := if j = i then 1 else 0

theorem bit_lt_two (j i : Fin 3) : bit j i < 2 := by
  unfold bit
  split <;> decide

private theorem bit_eq {i j : Fin 3} (h₁ : bit 1 i = bit 1 j) (h₂ : bit 2 i = bit 2 j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [bit]

/-- The actual barycentric lattice address with its usual binary place weights. -/
def code (a : ℕ → Fin 3) (j : Fin 3) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*code a j n + bit j (a n)

private theorem step_eq {A B x y : ℕ} (hx : x < 2) (hy : y < 2)
    (h : 2*A+x = 2*B+y) : A = B ∧ x = y := by omega

theorem code_determines (a b : ℕ → Fin 3) (n : ℕ)
    (h₁ : code a 1 n = code b 1 n) (h₂ : code a 2 n = code b 2 n) :
    ∀ i < n, a i = b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [code,code] at h₁ h₂
    obtain ⟨g₁,h₁⟩ := step_eq (bit_lt_two 1 (a n)) (bit_lt_two 1 (b n)) h₁
    obtain ⟨g₂,h₂⟩ := step_eq (bit_lt_two 2 (a n)) (bit_lt_two 2 (b n)) h₂
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
    · subst i
      exact bit_eq h₁ h₂
    · exact ih g₁ g₂ i h

/-- Two integer barycentric coordinates determine the entire finite cell word. -/
theorem finite_injective (n : ℕ) :
    Function.Injective (fun v : Words n ↦
      (code (extension v) 1 n,code (extension v) 2 n)) := by
  intro v w h
  have he := code_determines (extension v) (extension w) n
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  funext i
  simpa only [extension,dite_eq_left i.isLt] using he i i.isLt

/-- The lattice address plus the final compact point gives the literal barycentric weight. -/
theorem weight_word (a : ℕ → Fin 3) (j : Fin 3) (n : ℕ) (x : Plane) :
    weight j (word a n x) = (weight j x + (code a j n : ℝ)) / (2:ℝ)^n := by
  induction n generalizing x with
  | zero => simp [word,code]
  | succ n ih =>
    simp only [word,Function.comp_apply,ih,weight_map,pow_succ,code,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat]
    have h : (↑(bit j (a n)) : ℝ) = if j = a n then 1 else 0 := by
      unfold bit
      split <;> simp
    rw [h]
    field_simp
    ring

/-- Two cells reaching points within one cell-scale have nearby integer coordinates. -/
theorem code_distance (n : ℕ) (u v : Words n) (x y : Compact)
    (h : dist (cellMap n u x) (cellMap n v y) ≤ (1/2:ℝ)^n) (j : Fin 3) :
    |(code (extension u) j n : ℝ) - (code (extension v) j n : ℝ)| ≤ 3 := by
  let A : ℝ := code (extension u) j n
  let B : ℝ := code (extension v) j n
  let s := weight j x.val
  let t := weight j y.val
  have hs : 0 ≤ s := nonneg x j
  have hs' : s ≤ 1 := le_one x j
  have ht : 0 ≤ t := nonneg y j
  have ht' : t ≤ 1 := le_one y j
  have hWeight := weight_diff j (cellMap n u x).val (cellMap n v y).val
  change |weight j (word (extension u) n x.val) -
      weight j (word (extension v) n y.val)| ≤ 2*dist (cellMap n u x) (cellMap n v y) at hWeight
  rw [weight_word,weight_word] at hWeight
  have hw : |(s+A)/(2:ℝ)^n - (t+B)/(2:ℝ)^n| ≤ 2*(1/2:ℝ)^n :=
    hWeight.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have hp : 0 < (2:ℝ)^n := pow_pos (by norm_num) _
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hw
  have hy : (1/2:ℝ)^n * (2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  rw [mul_assoc,hy,mul_one] at hw
  have hb : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  change |A-B| ≤ 3
  rw [show A-B = (s+A-(t+B))-(s-t) by ring]
  exact (abs_sub _ _).trans (by linarith)

end BCCK.GasketCellLattice
