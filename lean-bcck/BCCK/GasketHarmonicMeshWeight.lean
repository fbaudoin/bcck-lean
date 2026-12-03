module
public import BCCK.GasketExactMeshInterpolation
public import BCCK.GasketLocalResistance

/-! # A deterministic exact harmonic extension on each literal mesh cell -/

@[expose] public section
open Function Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHarmonicMeshWeight
open GasketCompactSet GasketCellGluing GasketMeshWords GasketAddresses GasketSpatialCovers
open GasketContinuousEnergy GasketInterpolants GasketHarmonicApproximation GasketExactMeshInterpolation
open GasketInfinitePaths

theorem exists_harmonic (f : Plane → ℝ) :
    ∃ v : Interpolant f, (∀ x : Compact, v.value x ∈ Icc (low f) (high f)) ∧
      formEnergy v.value = ENNReal.ofReal (GasketCellEnergy.boundaryEnergy f) := by
  have hb (j : Fin 3) : f (vertex j) ∈ Icc (low f) (high f) := by
    fin_cases j <;> simp [low,high]
  obtain ⟨u,hbdy,hr,hE⟩ := GasketCompactHarmonic.exists_minimizer
    (fun j ↦ f (vertex j)) (low f) (high f) hb
  exact ⟨⟨u,hbdy⟩,hr,hE⟩

/-- The canonical choice of a compact harmonic extension for these exact boundary data. -/
def harmonic (f : Plane → ℝ) : Interpolant f := (exists_harmonic f).choose

theorem harmonic_range (f : Plane → ℝ) (x : Compact) :
    (harmonic f).value x ∈ Icc (low f) (high f) := by
  simpa only [harmonic] using (exists_harmonic f).choose_spec.1 x

theorem harmonic_energy (f : Plane → ℝ) :
    formEnergy (harmonic f).value = ENNReal.ofReal (GasketCellEnergy.boundaryEnergy f) := by
  simpa only [harmonic] using (exists_harmonic f).choose_spec.2

/-- Literal harmonic extension of all original depth-n mesh values. -/
def interpolate : (n : ℕ) → (f : Plane → ℝ) → Interpolant f
  | 0, f => harmonic f
  | n+1, f => refine f (fun i ↦ interpolate n (f ∘ map i))

theorem interpolate_child (n : ℕ) (f : Plane → ℝ) (i : Fin 3) (x : Compact) :
    (interpolate (n+1) f).value (GasketCellGluing.cell i x) =
      (interpolate n (f ∘ map i)).value x :=
  glue_cell (fun j ↦ (interpolate n (f ∘ map j)).value)
    (childCompatible f (fun j ↦ interpolate n (f ∘ map j))) i x

theorem interpolate_cellWord (v : List (Fin 3)) (f : Plane → ℝ) (x : Compact) :
    (interpolate v.length f).value (cellWord v x) =
      (harmonic (f ∘ GasketCellResistance.cellMap v)).value x := by
  induction v generalizing f with
  | nil => rfl
  | cons i v ih =>
    change (interpolate (v.length+1) f).value (GasketCellGluing.cell i (cellWord v x)) = _
    rw [interpolate_child,ih]
    rfl

theorem inclusion_cellWord (n : ℕ) (w : Words n) (z : Compact) :
    inclusion (cellWord (List.ofFn w) z) = cellMap n w z := by
  have hword : List.ofFn w = List.ofFn (fun i : Fin n ↦ extension w i) :=
    congrArg List.ofFn (funext (extension_fin w · |>.symm))
  apply Subtype.ext
  change (cellWord (List.ofFn w) z).val = word (extension w) n z.val
  rw [cellWord_val,hword,GasketMeshWords.ofFn_word]

theorem interpolate_word (n : ℕ) (w : Words n) (f : Plane → ℝ) (x : Compact) :
    (interpolate n f).value (cellWord (List.ofFn w) x) =
      (harmonic (f ∘ word (extension w) n)).value x := by
  have he : List.ofFn w = List.ofFn (fun i : Fin n ↦ extension w i) :=
    congrArg List.ofFn (funext (extension_fin w · |>.symm))
  have h := interpolate_cellWord (List.ofFn w) f x
  rw [List.length_ofFn] at h
  have hw : GasketCellResistance.cellMap (List.ofFn w) = word (extension w) n := by
    rw [he,GasketMeshWords.ofFn_word]
  rwa [hw] at h

end BCCK.GasketHarmonicMeshWeight
