module
public import BCCK.GasketInterpolants
public import BCCK.GasketMeshWords

/-! Bounds from the actual raw mesh energy, with no continuity hypothesis on the raw data. -/
@[expose] public section
open Set Function
open scoped BigOperators ENNReal
noncomputable section
namespace BCCK.GasketInterpolationBounds
open GasketCompactSet GasketAddresses GasketBarycentric GasketInterpolants
  GasketCellGluing GasketMeshWords
  GasketEnergyLimit GasketCellResistance

/-- Uniform finite bound on the literal renormalized energies. -/
def EnergyBound (f : Plane → ℝ) (M : ℝ) : Prop := ∀ n : ℕ, energy n f ≤ M

theorem limit_le_of_bound (f : Plane → ℝ) (M : ℝ) (hM : EnergyBound f M) :
    limitEnergy f ≤ ENNReal.ofReal M := by
  apply iSup_le
  intro n
  exact ENNReal.ofReal_le_ofReal (hM n)

theorem word_bound (w : List (Fin 3)) (f : Plane → ℝ) (M : ℝ) (h₀ : 0 ≤ M)
    (hM : EnergyBound f M) : EnergyBound (f ∘ cellMap w) ((3/5 : ℝ)^w.length * M) := by
  intro n
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (by norm_num) _) h₀)).mp
  have h := (energy_le_limit n (f ∘ cellMap w)).trans ((word_energy w f).trans
    (mul_le_mul_right (limit_le_of_bound f M hM) _))
  simpa only [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3/5),
    ← ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0:ℝ) ≤ 3/5) w.length)] using h

theorem word_corner_bound (f : Plane → ℝ) (M : ℝ) (hM : EnergyBound f M)
    (w : List (Fin 3)) (j : Fin 3) :
    |f (cellMap w (vertex j)) - f (vertex 0)| ≤ Real.sqrt M := by
  obtain ⟨z,hz,he⟩ := word_mesh w j
  rw [he]
  exact Real.abs_le_sqrt ((GasketResistanceBound.from_origin w.length f z hz).trans
    (hM w.length))

/-- Barycentric averaging is a genuine convex average on the actual compact gasket. -/
theorem initial_bound (f : Plane → ℝ) (c B : ℝ) (x : Compact)
    (hb : ∀ i : Fin 3, |f (vertex i)-c| ≤ B) :
    |(initial f).value x - c| ≤ B := by
  have he : (initial f).value x - c = ∑ i : Fin 3, weight i x.val * (f (vertex i)-c) := by
    change (∑ i : Fin 3, weight i x.val * f (vertex i)) - c = _
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,sum_weight,one_mul]
  rw [he]
  calc
    _ ≤ ∑ i : Fin 3, |weight i x.val * (f (vertex i)-c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, weight i x.val * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (nonneg x i)]
      exact mul_le_mul_of_nonneg_left (hb i) (nonneg x i)
    _ = B := by rw [← Finset.sum_mul,sum_weight,one_mul]

/-- Actual interpolants stay in the closed convex range of their literal mesh values. -/
theorem interpolant_range (n : ℕ) (f : Plane → ℝ) (c B : ℝ)
    (hb : ∀ w : List (Fin 3), ∀ j : Fin 3, |f (cellMap w (vertex j))-c| ≤ B) (x : Compact) :
    |(interpolant n f).value x - c| ≤ B := by
  induction n generalizing f x with
  | zero => exact initial_bound f c B x (fun j ↦ hb [] j)
  | succ n ih =>
    rw [interpolant_decompose]
    apply ih (f ∘ map (label x))
    intro w j
    exact hb (label x::w) j

/-- This uses finite mesh energy, not raw continuity or a supplied continuum energy. -/
theorem interpolant_bound (n : ℕ) (f : Plane → ℝ) (M : ℝ) (hM : EnergyBound f M) (x : Compact) :
    |(interpolant n f).value x - f (vertex 0)| ≤ Real.sqrt M :=
  interpolant_range n f (f (vertex 0)) (Real.sqrt M) (word_corner_bound f M hM) x

/-- Exact reading inside EVERY literal finite cell, independent of a chosen address. -/
theorem interpolant_word (w : List (Fin 3)) (k : ℕ) (f : Plane → ℝ) (x : Compact) :
    (interpolant (w.length+k) f).value (cellWord w x) =
      (interpolant k (f ∘ cellMap w)).value x := by
  induction w generalizing f with
  | nil => simp [cellWord,cellMap]
  | cons i w ih =>
    rw [List.length_cons,show w.length+1+k = (w.length+k)+1 by omega]
    change (interpolant ((w.length+k)+1) f).value (cell i (cellWord w x)) = _
    rw [interpolant_cell,ih]
    rfl

def selectedWord (x : Compact) (n : ℕ) : List (Fin 3) :=
  List.ofFn (fun i : Fin n ↦ address x i)

theorem selectedWord_length (x : Compact) (n : ℕ) : (selectedWord x n).length = n :=
  List.length_ofFn

theorem selectedWord_covers (x : Compact) (n : ℕ) :
    cellWord (selectedWord x n) (tail^[n] x) = x := by
  apply Subtype.ext
  rw [cellWord_val]
  change cellMap (List.ofFn (fun i : Fin n ↦ address x i)) _ = _
  rw [ofFn_word]
  exact prefix_tail x n

theorem interpolant_selected (n k : ℕ) (f : Plane → ℝ) (x : Compact) :
    (interpolant (n+k) f).value x =
      (interpolant k (f ∘ cellMap (selectedWord x n))).value (tail^[n] x) := by
  have h := interpolant_word (selectedWord x n) k f (tail^[n] x)
  simpa only [selectedWord_length,selectedWord_covers] using h

/-- A bound at scale n follows from genuine word energy contraction. -/
theorem interpolant_step (n : ℕ) (f : Plane → ℝ) (M : ℝ) (h₀ : 0 ≤ M)
    (hM : EnergyBound f M) (x : Compact) :
    |(interpolant n f).value x - (interpolant (n+1) f).value x| ≤
      2 * Real.sqrt ((3/5 : ℝ)^n * M) := by
  let w := selectedWord x n
  let g := f ∘ cellMap w
  let y := tail^[n] x
  have hg := word_bound w f M h₀ hM
  have hw : w.length = n := selectedWord_length x n
  rw [hw] at hg
  have h₁ := interpolant_bound 0 g _ hg y
  have h₂ := interpolant_bound 1 g _ hg y
  have ha := abs_sub_le ((interpolant 0 g).value y) (g (vertex 0))
    ((interpolant 1 g).value y)
  rw [abs_sub_comm (g (vertex 0))] at ha
  have hread₀ := interpolant_selected n 0 f x
  have hread₁ := interpolant_selected n 1 f x
  rw [Nat.add_zero] at hread₀
  rw [hread₀,hread₁]
  exact ha.trans (by linarith)

end BCCK.GasketInterpolationBounds
