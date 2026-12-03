module
public import BCCK.GasketDyadicCellPartition
public import BCCK.GasketGeodesic
public import Mathlib.MeasureTheory.Measure.Real

/-! # Uniform physical-cell cover of intrinsic unit geodesics -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Function NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCellGeodesicCover
open GasketDilationSpace GasketIntrinsicMetric GasketSpatialCovers GasketAddresses
open GasketGlobalHarmonicWeight GasketUnitCellPartition GasketNormalizedMeasure

private theorem curve_distance_le (x y : Space) (s : unitInterval) (hxy : distance x y ≤ 1) :
    distance (GasketGeodesic.curve x y s) x ≤ 1 := by
  have hcurve := GasketGeodesic.curve_dist x y s 0
  rw [GasketGeodesic.curve_source] at hcurve
  rw [hcurve]
  have hs : dist s (0 : unitInterval) ≤ 1 := by
    change dist (s : ℝ) 0 ≤ 1
    rw [Real.dist_eq,sub_zero,abs_of_nonneg s.2.1]
    exact s.2.2
  exact (mul_le_mul_of_nonneg_left hs ENNReal.toReal_nonneg).trans
    (by rwa [mul_one])

private theorem curve_subset_expanded (x y : Space) (hxy : distance x y ≤ 1) :
    ∃ n, range (GasketGeodesic.curve x y) ⊆ GasketUnitVolume.expanded n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(‖x.val‖+1)) (by norm_num : (1:ℝ)<2)
  refine ⟨n,?_⟩
  rintro _ ⟨s,rfl⟩
  let a := GasketGeodesic.curve x y s
  have ha : dist a x ≤ 1 := (euclidean_le _ _).trans (curve_distance_le x y s hxy)
  have ha' : dist a.val x.val ≤ 1 := ha
  have hNorm : ‖a.val‖ ≤ ‖x.val‖+1 := by
    have h := norm_sub_norm_le (a.val) (x.val)
    rw [← dist_eq_norm] at h
    linarith
  have hball : a.val ∈ Metric.ball (0:GasketCompactSet.Plane) ((2:ℝ)^n/2) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hc : a.val ∈ carrier ∩ Metric.ball (0:GasketCompactSet.Plane) ((2:ℝ)^n/2) :=
    ⟨a.property,hball⟩
  rw [GasketProperness.carrier_inter_ball] at hc
  rcases hc.1 with ⟨b,hb,hba⟩
  refine ⟨GasketInfinitePaths.inclusion ⟨b,hb⟩, mem_range_self _, ?_⟩
  apply Subtype.ext
  change (2:ℝ)^(n:ℤ) • b = a.val
  simpa only [zpow_natCast] using hba

/-- The actual intrinsic unit geodesic meets only a uniformly bounded number of
physical unit cells in a single finite expansion. All selected cells are contained
in one fixed-radius intrinsic ball and are counted by their positive normalized mass. -/
theorem unit_cover :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Space, distance x y ≤ 1 →
      ∃ (n : ℕ) (I : Finset (Words n)), (I.card:ℝ) ≤ C ∧
        range (GasketGeodesic.curve x y) ⊆ ⋃ v ∈ I, cellSet n v := by
  classical
  obtain ⟨v,hv,hvlow⟩ := GasketUnitCellMass.real_mass_lower
  obtain ⟨c,A,_,hA,hAH⟩ := GasketBallVolume.ahlfors
  let R := 2+diameterBound
  have hR : 0 < R := by
    dsimp [R]
    linarith [diameterBound_nonneg]
  let M := A*R^GasketSetCorollaries.hausdorffExponent
  have hM : 0 < M := mul_pos hA (Real.rpow_pos_of_pos hR _)
  refine ⟨M/v,div_pos hM hv,?_⟩
  intro x y hxy
  obtain ⟨n,hRange⟩ := curve_subset_expanded x y hxy
  let J := Finset.univ.filter (fun i : Words n ↦
    (cellSet n i ∩ range (GasketGeodesic.curve x y)).Nonempty)
  have hJ : range (GasketGeodesic.curve x y) ⊆ ⋃ i ∈ J, cellSet n i := by
    intro z hz
    have he := hRange hz
    rw [← cellSet_cover n] at he
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨?_,hi⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hi,hz⟩
  have hball : (⋃ i ∈ J, cellSet n i) ⊆ GasketBallVolume.ball x R := by
    intro z hz
    obtain ⟨i,hiz⟩ := mem_iUnion.mp hz
    obtain ⟨hi,hzi⟩ := mem_iUnion.mp hiz
    obtain ⟨b,hbi,s,rfl⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨z₀,rfl⟩ := hzi
    obtain ⟨b₀,hb₀⟩ := hbi
    change distance (unitCell n i z₀) x < R
    have hlocal := unitCell_distance n i z₀ b₀
    rw [hb₀] at hlocal
    have hglobal := curve_distance_le x y s hxy
    have htri := distance_triangle (unitCell n i z₀) (GasketGeodesic.curve x y s) x
    dsimp [R]
    linarith
  refine ⟨n,J,?_,hJ⟩
  have hMeasure := (hAH x R hR).2
  have hfin : normalized (GasketBallVolume.ball x R) ≠ ⊤ :=
    (hMeasure.trans_lt ENNReal.ofReal_lt_top).ne
  have hbound : normalized.real (GasketBallVolume.ball x R) ≤ M := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMeasure).trans_eq
      (ENNReal.toReal_ofReal hM.le)
  have hmCell (i : Words n) (hi : i ∈ J) : normalized (cellSet n i) ≠ ⊤ := by
    have hsub : cellSet n i ⊆ ⋃ j ∈ J, cellSet n j := by
      intro z hz
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hz⟩⟩
    exact ne_top_of_le_ne_top hfin (measure_mono (hsub.trans hball))
  have hDisj : Set.Pairwise (↑J) (AEDisjoint normalized on cellSet n) :=
    fun i _ j _ hij ↦ cellSet_aeDisjoint n hij
  have hEq := measureReal_biUnion_finset₀ (μ := normalized) hDisj
    (fun i _ ↦ (measurable_cellSet n i).nullMeasurableSet) hmCell
  have hSum : (J.card:ℝ)*v ≤ normalized.real (⋃ i ∈ J, cellSet n i) := by
    rw [hEq]
    calc
      _ = ∑ _ ∈ J, v := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ hvlow n i)
  apply (le_div_iff₀ hv).mpr
  exact hSum.trans ((measureReal_mono hball hfin).trans hbound)

end BCCK.GasketCellGeodesicCover
