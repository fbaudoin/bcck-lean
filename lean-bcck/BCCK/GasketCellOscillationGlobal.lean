module
public import BCCK.GasketCellGeodesicCover
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-! # From oscillations on single gasket cells to intrinsic pairs -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCellOscillationGlobal
open GasketDilationSpace GasketIntrinsicMetric GasketSpatialCovers GasketAddresses
open GasketGlobalHarmonicWeight GasketUnitCellPartition GasketDyadicCellPartition

private theorem unit_bound (C : ℝ)
    (hcover : ∀ x y : Space, distance x y ≤ 1 →
      ∃ (n : ℕ) (I : Finset (Words n)), (I.card:ℝ) ≤ C ∧
        range (GasketGeodesic.curve x y) ⊆ ⋃ v ∈ I, cellSet n v)
    (f : Space → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 ≤ ε)
    (hcell : ∀ n (v : Words n) (z z' : Compact),
      |f (unitCell n v z)-f (unitCell n v z')| ≤ ε)
    (x y : Space) (hxy : distance x y ≤ 1) :
    |f x-f y| ≤ C*ε := by
  classical
  obtain ⟨n,I,hI,hRange⟩ := hcover x y hxy
  let : CompactSpace Compact := isCompact_iff_compactSpace.mp GasketCompactSet.compact.isCompact
  have hmin (v : Words n) : ∃ lo, IsLeast (range (fun z : Compact ↦ f (unitCell n v z))) lo := by
    exact (isCompact_range (hf.comp (continuous_unitCell n v))).exists_isLeast
      ⟨f (unitCell n v GasketApproximatePaths.root),mem_range_self _⟩
  choose lo hlo using hmin
  have hcell_interval (v : Words n) : f '' cellSet n v ⊆ Icc (lo v) (lo v+ε) := by
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    obtain ⟨z₀,hz₀⟩ := (hlo v).1
    have hl := (hlo v).2 (mem_range_self z)
    have h := hcell n v z z₀
    change f (unitCell n v z₀) = lo v at hz₀
    rw [hz₀] at h
    refine ⟨hl,?_⟩
    linarith [(le_abs_self _).trans h]
  let g (s : unitInterval) := f (GasketGeodesic.curve x y s)
  have hg : Continuous g := hf.comp (GasketGeodesic.path_lipschitz x y).continuous
  have hx : g 0 = f x := congrArg f (GasketGeodesic.curve_source x y)
  have hy : g 1 = f y := congrArg f (GasketGeodesic.curve_target x y)
  have hiv : uIcc (f y) (f x) ⊆ range g := by
    rw [← hx, ← hy]
    rcases le_total (g 1) (g 0) with h | h
    · rw [uIcc_of_le h]
      exact intermediate_value_univ 1 0 hg
    · rw [uIcc_comm, uIcc_of_le h]
      exact intermediate_value_univ 0 1 hg
  have hiv' : uIcc (f y) (f x) ⊆ ⋃ v ∈ I, Icc (lo v) (lo v+ε) := by
    intro t ht
    obtain ⟨s,rfl⟩ := hiv ht
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hRange (mem_range_self s))
    obtain ⟨hvI,hvc⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hvI,hcell_interval v ⟨_,hvc,rfl⟩⟩⟩
  have hm := (measure_mono (μ := volume) hiv').trans
    (measure_biUnion_finset_le (μ := volume) I (fun v ↦ Icc (lo v) (lo v+ε)))
  rw [Real.volume_interval] at hm
  simp_rw [Real.volume_Icc,add_sub_cancel_left] at hm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hε), Finset.sum_const, nsmul_eq_mul] at hm
  have hmul : 0 ≤ (I.card:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) hε
  exact ((ENNReal.ofReal_le_ofReal_iff hmul).mp hm).trans
    (mul_le_mul_of_nonneg_right hI hε)

/-- A scale-independent within-cell oscillation bound gives a bound with a
uniform constant for any two points within the literal dyadic length. -/
theorem bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (f : Space → ℝ), Continuous f →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ n (v : Words n) (z z' : Compact),
        |f (scaledCell m n v z)-f (scaledCell m n v z')| ≤ ε) →
      ∀ x y : Space, distance x y ≤ (2:ℝ)^m → |f x-f y| ≤ C*ε := by
  obtain ⟨C,hC,hcover⟩ := GasketCellGeodesicCover.unit_cover
  refine ⟨C,hC,?_⟩
  intro m f hf ε hε hcell x y hxy
  let a := dilation (-m) x
  let b := dilation (-m) y
  let g (x : Space) := f (dilation m x)
  have hg : Continuous g := hf.comp (GasketInfinitePaths.lipschitz_dilation m).continuous
  have hab : distance a b ≤ 1 := by
    change distance (dilation (-m) x) (dilation (-m) y) ≤ 1
    rw [distance_dilation,zpow_neg]
    have hp : 0 < (2:ℝ)^m := zpow_pos (by norm_num) _
    exact (mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hp.le)).trans_eq (inv_mul_cancel₀ hp.ne')
  have hx : dilation m a = x := by
    simpa only [neg_neg] using GasketEnergyDensity.dilation_inverse (-m) x
  have hy : dilation m b = y := by
    simpa only [neg_neg] using GasketEnergyDensity.dilation_inverse (-m) y
  have h := unit_bound C hcover g hg ε hε hcell a b hab
  simpa only [g,hx,hy] using h

/-- The same uniform result using any two points in each literal physical dyadic cell. -/
theorem bound_on_cell_sets :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (f : Space → ℝ), Continuous f →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ (n : ℕ) (v : Words n), ∀ x ∈ scaledCellSet m n v, ∀ y ∈ scaledCellSet m n v,
        |f x-f y| ≤ ε) →
      ∀ x y : Space, distance x y ≤ (2:ℝ)^m → |f x-f y| ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := bound
  exact ⟨C,hC,fun m f hf ε hε hl ↦ h m f hf ε hε
    (fun n v z z' ↦ hl n v _ (mem_range_self z) _ (mem_range_self z'))⟩

end BCCK.GasketCellOscillationGlobal
