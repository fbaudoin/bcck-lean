module
public import BCCK.GasketGlobalHarmonicWeight

/-! # Uniform pointwise and energy estimates for the actual gasket weight -/

@[expose] public section
open Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHarmonicWeightBounds
open GasketDilationSpace GasketIntrinsicMetric GasketCompactSet GasketCellGluing
open GasketContinuousEnergy GasketHarmonicMeshWeight GasketHarmonicApproximation
open GasketGlobalHarmonicWeight GasketSpatialCovers GasketAddresses

local notation "D" => diameterBound

theorem cellData_oscillation (x : Space) (L : ℝ) (n : ℕ) (v : Words n) (i j : Fin 3) :
    |cellData x L n v (vertex i)-cellData x L n v (vertex j)| ≤ D := by
  rw [show vertex i = (corner i).val from rfl,show vertex j = (corner j).val from rfl,
    cellData_at,cellData_at]
  exact (clipped_contraction x L _ _).trans (unitCell_distance n v _ _)

theorem cellData_energy (x : Space) (L : ℝ) (n : ℕ) (v : Words n) :
    GasketCellEnergy.boundaryEnergy (cellData x L n v) ≤ 3*D^2 := by
  have h (i j : Fin 3) : (cellData x L n v (vertex i)-cellData x L n v (vertex j))^2 ≤ D^2 := by
    have hs := (sq_le_sq₀ (abs_nonneg _) diameterBound_nonneg).mpr (cellData_oscillation x L n v i j)
    rwa [sq_abs] at hs
  unfold GasketCellEnergy.boundaryEnergy PAM.GasketHarmonicExtension.boundaryEnergy
  linarith [h 0 1,h 0 2,h 1 2]

/-- The global weight on an actual unit cell, in the original compact coordinates. -/
def cellProfile (x : Space) (L : ℝ) (n : ℕ) (v : Words n) : C(Compact,ℝ) :=
  ⟨weight x L ∘ unitCell n v,(continuous_weight x L).comp (continuous_unitCell n v)⟩

theorem cellProfile_energy_eq (x : Space) (L : ℝ) (n : ℕ) (v : Words n) :
    formEnergy (cellProfile x L n v) =
      ENNReal.ofReal (GasketCellEnergy.boundaryEnergy (cellData x L n v)) := by
  have he : cellProfile x L n v = (harmonic (cellData x L n v)).value := by
    ext z
    exact weight_unitCell x L n v z
  rw [he,harmonic_energy]

/-- Every literal unit cell has the same uniform energy bound, independently of the truncation. -/
theorem cellProfile_energy_le (x : Space) (L : ℝ) (n : ℕ) (v : Words n) :
    formEnergy (cellProfile x L n v) ≤ ENNReal.ofReal (3*D^2) := by
  rw [cellProfile_energy_eq]
  exact ENNReal.ofReal_le_ofReal (cellData_energy x L n v)

private theorem low_high_le (x : Space) (L : ℝ) (n : ℕ) (v : Words n) :
    high (cellData x L n v)-low (cellData x L n v) ≤ D := by
  let f := cellData x L n v
  have h (i j : Fin 3) : f (vertex i) ≤ f (vertex j)+D := by
    have hv := (abs_le.mp (cellData_oscillation x L n v i j)).2
    change f (vertex i)-f (vertex j) ≤ D at hv
    linarith
  have h' (j : Fin 3) : high f-D ≤ f (vertex j) := by
    have hh : high f ≤ f (vertex j)+D :=
      max_le (h 0 j) (max_le (h 1 j) (h 2 j))
    linarith
  change high f-low f ≤ D
  have he : high f-D ≤ low f := le_min (h' 0) (le_min (h' 1) (h' 2))
  linarith

theorem cellProfile_oscillation (x : Space) (L : ℝ) (n : ℕ) (v : Words n) (y z : Compact) :
    |cellProfile x L n v y-cellProfile x L n v z| ≤ D := by
  change |weight x L (unitCell n v y)-weight x L (unitCell n v z)| ≤ D
  rw [weight_unitCell,weight_unitCell]
  have hy := harmonic_range (cellData x L n v) y
  have hz := harmonic_range (cellData x L n v) z
  have hh := low_high_le x L n v
  exact abs_le.mpr ⟨by linarith [hy.1,hz.2],by linarith [hy.2,hz.1]⟩

theorem weight_range (x : Space) {L : ℝ} (hL : 0 ≤ L) (y : Space) :
    weight x L y ∈ Icc 0 L := by
  obtain ⟨n,v,z,rfl⟩ := unitCell_cover y
  rw [weight_unitCell]
  have h (i : Fin 3) : cellData x L n v (vertex i) ∈ Icc 0 L := by
    rw [show vertex i = (corner i).val from rfl,cellData_at]
    exact clipped_range x hL _
  exact Icc_subset_Icc (le_min (h 0).1 (le_min (h 1).1 (h 2).1))
    (max_le (h 0).2 (max_le (h 1).2 (h 2).2)) (harmonic_range _ z)

/-- The original clipped intrinsic distance is approximated uniformly to one cell diameter. -/
theorem weight_error (x : Space) (L : ℝ) (y : Space) :
    |weight x L y-clippedDistance x L y| ≤ D := by
  obtain ⟨n,v,z,rfl⟩ := unitCell_cover y
  let A := clippedDistance x L (unitCell n v z)
  let f := cellData x L n v
  have hb (i : Fin 3) : f (vertex i) ∈ Icc (A-D) (A+D) := by
    change cellData x L n v (corner i).val ∈ _
    rw [cellData_at]
    have h := (abs_le.mp ((clipped_contraction x L _ _).trans
      (unitCell_distance n v (corner i) z)))
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have he := Icc_subset_Icc (le_min (hb 0).1 (le_min (hb 1).1 (hb 2).1))
    (max_le (hb 0).2 (max_le (hb 1).2 (hb 2).2)) (harmonic_range f z)
  rw [weight_unitCell]
  change |(harmonic f).value z-A| ≤ D
  exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩

/-- The weight separates its center from a target by the initial clipped distance up to a uniform loss. -/
theorem weight_separation (x y : Space) (L : ℝ) (hL : 0 ≤ L) :
    min L (distance x y)-2*D ≤ weight x L y-weight x L x := by
  have hx := (abs_le.mp (weight_error x L x)).2
  have hy := (abs_le.mp (weight_error x L y)).1
  rw [clippedDistance,distance_self,min_eq_right hL] at hx
  unfold clippedDistance at hy
  linarith

end BCCK.GasketHarmonicWeightBounds
