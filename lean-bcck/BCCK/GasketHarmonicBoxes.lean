module
public import BCCK.GasketCompactHarmonicResidual
public import BCCK.GasketHarmonicChild

/-! # Boundary oscillation and one-step contraction for literal compact harmonic boxes -/

@[expose] public section
open Set
open scoped ENNReal
noncomputable section

namespace BCCK.GasketHarmonicBoxes
open GasketCompactSet GasketAddresses GasketCellGluing GasketContinuousEnergy
open GasketCompactHarmonicResidual GasketHarmonicApproximation GasketHarmonicMeshWeight

def lower (f : C(Compact,ℝ)) : ℝ :=
  min (f (corner 0)) (min (f (corner 1)) (f (corner 2)))

def upper (f : C(Compact,ℝ)) : ℝ :=
  max (f (corner 0)) (max (f (corner 1)) (f (corner 2)))

def width (f : C(Compact,ℝ)) : ℝ := upper f-lower f

theorem in_box (f : C(Compact,ℝ)) (i : Fin 3) :
    f (corner i) ∈ Icc (lower f) (upper f) := by
  fin_cases i <;> simp [lower,upper]

theorem box_contained (f : C(Compact,ℝ)) {l r : ℝ}
    (h : ∀ i : Fin 3, f (corner i) ∈ Icc l r) :
    l ≤ lower f ∧ upper f ≤ r :=
  ⟨le_min (h 0).1 (le_min (h 1).1 (h 2).1),max_le (h 0).2 (max_le (h 1).2 (h 2).2)⟩

theorem width_le (f : C(Compact,ℝ)) {l r : ℝ}
    (h : ∀ i : Fin 3, f (corner i) ∈ Icc l r) : width f ≤ r-l := by
  obtain ⟨hl,hr⟩ := box_contained f h
  unfold width
  linarith

theorem replace_range (f : C(Compact,ℝ)) (x : Compact) :
    replace f x ∈ Icc (lower f) (upper f) := by
  have h := harmonic_range (planeVersion f) x
  have hv (j : Fin 3) : planeVersion f (vertex j) = f (corner j) :=
    planeVersion_at f (corner j)
  simp only [low,high,hv] at h
  exact h

theorem replace_minimal (f : C(Compact,ℝ)) :
    formEnergy (replace f) = ENNReal.ofReal (GasketCellEnergy.boundaryEnergy (planeVersion (replace f))) := by
  have hv (j : Fin 3) : planeVersion (replace f) (vertex j) = planeVersion f (vertex j) := by
    change planeVersion (replace f) (corner j).val = planeVersion f (corner j).val
    rw [planeVersion_at,planeVersion_at,replace_corner]
  simp only [GasketCellEnergy.boundaryEnergy,hv]
  exact harmonic_energy (planeVersion f)

theorem child_corner_range (f : C(Compact,ℝ)) (i j : Fin 3) :
    replace f (cell i (corner j)) ∈
      Icc ((2/5:ℝ)*f (corner i)+(3/5:ℝ)*lower f)
        ((2/5:ℝ)*f (corner i)+(3/5:ℝ)*upper f) := by
  let H := planeVersion (replace f)
  have hh : GasketEnergyLimit.limitEnergy H = ENNReal.ofReal (GasketCellEnergy.boundaryEnergy H) :=
    replace_minimal f
  have hv (k : Fin 3) : H (vertex k) = f (corner k) := by
    change planeVersion (replace f) (corner k).val = f (corner k)
    rw [planeVersion_at,replace_corner]
  have h := GasketHarmonicChild.child_corners H hh
    (fun k ↦ by rw [hv]; exact in_box f k) i j
  rw [hv] at h
  have hx : H (map i (vertex j)) = replace f (cell i (corner j)) :=
    planeVersion_at (replace f) (cell i (corner j))
  rwa [hx] at h

/-- Bounded residuals increase the exact harmonic one-cell contraction by twice
the pointwise residual bound. -/
theorem child_width (f g : C(Compact,ℝ)) (i : Fin 3) (E : ℝ)
    (hg : ∀ x, g x = f (cell i x)) (he : ∀ x, |(residual f).val x| ≤ E) :
    width g ≤ (3/5:ℝ)*width f+2*E := by
  let l := (2/5:ℝ)*f (corner i)+(3/5:ℝ)*lower f-E
  let r := (2/5:ℝ)*f (corner i)+(3/5:ℝ)*upper f+E
  have h (j : Fin 3) : g (corner j) ∈ Icc l r := by
    obtain ⟨hl,hr⟩ := child_corner_range f i j
    have hd := abs_le.mp (he (cell i (corner j)))
    change -E ≤ f (cell i (corner j))-replace f (cell i (corner j)) ∧
      f (cell i (corner j))-replace f (cell i (corner j)) ≤ E at hd
    rw [hg]
    constructor <;> dsimp [l,r] <;> linarith [hd.1,hd.2]
  apply (width_le g h).trans_eq
  dsimp [l,r,width]
  ring

theorem actual_oscillation (f : C(Compact,ℝ)) (E : ℝ)
    (he : ∀ x, |(residual f).val x| ≤ E) (x y : Compact) :
    |f x-f y| ≤ width f+2*E := by
  obtain ⟨hx,hx'⟩ := replace_range f x
  obtain ⟨hy,hy'⟩ := replace_range f y
  have hE (z : Compact) : -E ≤ f z-replace f z ∧ f z-replace f z ≤ E :=
    abs_le.mp (he z)
  apply abs_le.mpr
  unfold width
  exact ⟨by linarith [(hE x).1,(hE y).2],by linarith [(hE x).2,(hE y).1]⟩

end BCCK.GasketHarmonicBoxes
