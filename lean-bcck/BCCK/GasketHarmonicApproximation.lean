module
public import BCCK.GasketCompactHarmonic
public import BCCK.GasketInfiniteEnergy
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Finite-energy uniform approximation on the compact gasket -/

@[expose] public section
open Filter Function Set
open scoped BigOperators ENNReal Topology
noncomputable section

namespace BCCK.GasketHarmonicApproximation
open GasketCompactSet GasketAddresses GasketCellGluing GasketCellResistance GasketMeshWords
open GasketEnergyLimit GasketContinuousEnergy GasketInterpolants

/-- Gluing through the physical child intersections yields exactly the sum of child energies. -/
theorem glue_energy (v : Fin 3 → C(Compact,ℝ)) (hv : ∀ i j, v i (corner j) = v j (corner i)) :
    formEnergy (glue v hv) =
      ENNReal.ofReal (5/3:ℝ) * ∑ i : Fin 3, formEnergy (v i) := by
  rw [formEnergy,limitEnergy_selfsimilar]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply GasketInfiniteEnergy.limit_congr
  intro x hx
  let y : Compact := ⟨x,hx⟩
  have hval := planeVersion_at (glue v hv) (cell i y)
  change planeVersion (glue v hv) (map i x) = _ at hval
  change planeVersion (glue v hv) (map i x) = planeVersion (v i) y.val
  rw [hval,planeVersion_at,glue_cell]

theorem refine_energy (f : Plane → ℝ) (v : ∀ i : Fin 3, Interpolant (f ∘ map i)) :
    formEnergy (refine f v).value =
      ENNReal.ofReal (5/3:ℝ) * ∑ i : Fin 3, formEnergy (v i).value :=
  glue_energy _ (childCompatible f v)

def low (f : Plane → ℝ) : ℝ := min (f (vertex 0)) (min (f (vertex 1)) (f (vertex 2)))

def high (f : Plane → ℝ) : ℝ := max (f (vertex 0)) (max (f (vertex 1)) (f (vertex 2)))

private theorem corner_in (f : Plane → ℝ) (j : Fin 3) : f (vertex j) ∈ Icc (low f) (high f) := by
  fin_cases j <;> simp [low,high]

theorem exists_initial (f : Plane → ℝ) :
    ∃ v : Interpolant f, (∀ x, v.value x ∈ Icc (low f) (high f)) ∧ formEnergy v.value < ∞ := by
  obtain ⟨u,hcorner,hrange,he⟩ := GasketCompactHarmonic.exists_minimizer (fun j ↦ f (vertex j))
    (low f) (high f) (corner_in f)
  exact ⟨⟨u,hcorner⟩,hrange,he ▸ ENNReal.ofReal_lt_top⟩

/-- A minimum-energy interpolation of the three original corner values. -/
def initial (f : Plane → ℝ) : Interpolant f := (exists_initial f).choose

theorem initial_range (f : Plane → ℝ) (l r : ℝ) (h : ∀ j, f (vertex j) ∈ Icc l r)
    (x : Compact) : (initial f).value x ∈ Icc l r := by
  have hl : l ≤ low f := le_min (h 0).1 (le_min (h 1).1 (h 2).1)
  have hr : high f ≤ r := max_le (h 0).2 (max_le (h 1).2 (h 2).2)
  exact Icc_subset_Icc hl hr ((exists_initial f).choose_spec.1 x)

/-- Piecewise harmonic interpolation over the actual level-n cells. -/
def approximate : (n : ℕ) → (f : Plane → ℝ) → Interpolant f
  | 0, f => initial f
  | n+1, f => refine f (fun i ↦ approximate n (f ∘ map i))

theorem approximate_finite (n : ℕ) (f : Plane → ℝ) : formEnergy (approximate n f).value < ∞ := by
  induction n generalizing f with
  | zero => exact (exists_initial f).choose_spec.2
  | succ n ih =>
    rw [approximate,refine_energy]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ ↦ ih _)

theorem approximate_word (w : List (Fin 3)) (f : Plane → ℝ) (x : Compact) :
    (approximate w.length f).value (cellWord w x) = (initial (f ∘ cellMap w)).value x := by
  induction w generalizing f with
  | nil => simp [approximate,cellWord,cellMap]
  | cons i w ih =>
    change (refine f (fun j ↦ approximate w.length (f ∘ map j))).value (cell i (cellWord w x)) = _
    change glue (fun j ↦ (approximate w.length (f ∘ map j)).value)
      (childCompatible f (fun j ↦ approximate w.length (f ∘ map j))) (cell i (cellWord w x)) = _
    rw [glue_cell,ih]
    rfl

/-- Physical cell words contract distances by their exact mesh scale. -/
theorem dist_word_le (w : List (Fin 3)) (x y : Compact) :
    dist (cellWord w x) (cellWord w y) ≤ (1/2:ℝ)^w.length * dist x y := by
  induction w with
  | nil => simp [cellWord]
  | cons i w ih =>
    change dist (map i (cellWord w x).val) (map i (cellWord w y).val) ≤
      (1/2:ℝ)^(w.length+1) * dist x y
    have H := (lipschitz_map i).dist_le_mul (cellWord w x).val (cellWord w y).val
    change dist (map i (cellWord w x).val) (map i (cellWord w y).val) ≤
      (1/2:ℝ) * dist (cellWord w x) (cellWord w y) at H
    calc
      _ ≤ (1/2:ℝ) * ((1/2:ℝ)^w.length * dist x y) :=
        H.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
      _ = _ := by rw [pow_succ]; ring

/-- Every continuous function on the compact gasket is uniformly approximable by
continuous finite-energy functions preserving all three original corner values. -/
theorem exists_approximation (f : C(Compact,ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : C(Compact,ℝ), formEnergy v < ∞ ∧
      (∀ j, v (corner j) = f (corner j)) ∧ ∀ x, |v x - f x| ≤ ε := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  let D := Metric.diam (univ : Set Compact)
  have hD (x y : Compact) : dist x y ≤ D :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  have hp : Tendsto (fun n : ℕ ↦ (1/2:ℝ)^n*D) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (by norm_num)).mul_const D
  obtain ⟨n,hn⟩ := (hp.eventually (gt_mem_nhds hδ)).exists
  let v := approximate n (planeVersion f)
  refine ⟨v.value,approximate_finite n _,fun j ↦ (v.boundary j).trans (planeVersion_at f (corner j)),?_⟩
  intro x
  let w := GasketInterpolationBounds.selectedWord x n
  let y := GasketAddresses.tail^[n] x
  have hw : w.length = n := GasketInterpolationBounds.selectedWord_length x n
  have hx : cellWord w y = x := GasketInterpolationBounds.selectedWord_covers x n
  have hrange : (initial (planeVersion f ∘ cellMap w)).value y ∈ Icc (f x-ε) (f x+ε) := by
    apply initial_range
    intro j
    have hd : dist (cellWord w (corner j)) x < δ := by
      rw [← hx]
      exact ((dist_word_le w (corner j) y).trans
        (mul_le_mul_of_nonneg_left (hD _ _) (pow_nonneg (by norm_num) _))).trans_lt (hw.symm ▸ hn)
    have hc : |f (cellWord w (corner j)) - f x| < ε := by
      simpa only [Real.dist_eq] using hδ' hd
    change planeVersion f (cellMap w (corner j).val) ∈ Icc _ _
    rw [← cellWord_val,planeVersion_at]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hc
    exact ⟨by linarith,by linarith⟩
  have hv : v.value x = (initial (planeVersion f ∘ cellMap w)).value y := by
    rw [← hx]
    simpa only [hw] using approximate_word w (planeVersion f) y
  rw [hv]
  exact abs_le.mpr ⟨by linarith [hrange.1],by linarith [hrange.2]⟩

end BCCK.GasketHarmonicApproximation
