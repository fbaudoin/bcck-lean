module
public import BCCK.GasketGlobalHarmonicWeight
public import BCCK.GasketCellMassComparison

/-! # Literal physical unit-cell partitions and their normalized measure -/

@[expose] public section
open Set Function MeasureTheory
open scoped BigOperators ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketUnitCellPartition
open GasketCompactSet GasketCellGluing GasketAddresses GasketSpatialCovers
open GasketGlobalHarmonicWeight GasketExactMeshInterpolation
open GasketDilationSpace GasketInfinitePaths GasketNormalizedMeasure
open GasketSetCorollaries

local notation "μ" => normalized
local notation "dh" => hausdorffExponent

private def c (n : ℕ) (v : Words n) (z : Compact) : Compact :=
  ⟨word (extension v) n z.val,word_mem (extension v) n z.property⟩

private theorem c_cons (n : ℕ) (i : Fin 3) (v : Words n) (z : Compact) :
    c (n+1) (Fin.cons i v) z = GasketCellGluing.cell i (c n v z) := by
  apply Subtype.ext
  change word (extension (Fin.cons i v)) (n+1) z.val = map i (word (extension v) n z.val)
  rw [word_cons]
  rfl

private theorem c_split (n : ℕ) (v : Words (n+1)) (z : Compact) :
    c (n+1) v z = GasketCellGluing.cell (v 0) (c n (Fin.tail v) z) := by
  conv_lhs => rw [← Fin.cons_self_tail v]
  exact c_cons n (v 0) (Fin.tail v) z

private theorem c_inter (n : ℕ) {v w : Words n} (hne : v ≠ w) :
    (range (c n v) ∩ range (c n w)).Subsingleton := by
  induction n with
  | zero => exact False.elim (hne (Subsingleton.elim v w))
  | succ n ih =>
    rintro _ ⟨⟨x,rfl⟩,⟨y,hy⟩⟩ _ ⟨⟨u,rfl⟩,⟨s,hs⟩⟩
    rw [c_split n v x,c_split n v u]
    rw [c_split n w y,c_split n v x] at hy
    rw [c_split n w s,c_split n v u] at hs
    by_cases hhead : v 0 = w 0
    · have hne' : Fin.tail v ≠ Fin.tail w := by
        intro he
        apply hne
        calc
          v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
          _ = Fin.cons (w 0) (Fin.tail w) := by rw [hhead,he]
          _ = w := Fin.cons_self_tail w
      rw [hhead] at hy hs ⊢
      apply congrArg (GasketCellGluing.cell (w 0))
      exact ih hne' ⟨mem_range_self x,⟨y,cell_injective _ hy⟩⟩
        ⟨mem_range_self u,⟨s,cell_injective _ hs⟩⟩
    · rw [(cell_intersection hhead hy.symm).1,
          (cell_intersection hhead hs.symm).1]

/-- A physical unit cell, regarded as a subset of the original carrier. -/
def cellSet (n : ℕ) (v : Words n) : Set Space := range (unitCell n v)

theorem measurable_cellSet (n : ℕ) (v : Words n) : MeasurableSet (cellSet n v) :=
  (isCompact_range (continuous_unitCell n v)).isClosed.measurableSet

theorem cellSet_eq_image (n : ℕ) (v : Words n) :
    cellSet n v = dilation (n:ℤ) '' GasketSpatialCovers.cell n v := by
  change range (dilation (n:ℤ) ∘ cellMap n v) = _
  rw [range_comp]
  rfl

/-- Distinct physical unit cells in the same finite copy meet at most at one point. -/
theorem cellSet_inter (n : ℕ) {v w : Words n} (hne : v ≠ w) :
    (cellSet n v ∩ cellSet n w).Subsingleton := by
  rintro _ ⟨⟨x,rfl⟩,⟨y,hy⟩⟩ _ ⟨⟨u,rfl⟩,⟨s,hs⟩⟩
  have hp : c n w y = c n v x :=
    GasketEnergyZeroExtension.inclusion_injective ((dilation (n:ℤ)).injective hy)
  have hq : c n w s = c n v u :=
    GasketEnergyZeroExtension.inclusion_injective ((dilation (n:ℤ)).injective hs)
  exact congrArg (dilation (n:ℤ) ∘ inclusion)
    (c_inter n hne ⟨mem_range_self x,⟨y,hp⟩⟩ ⟨mem_range_self u,⟨s,hq⟩⟩)

theorem normalized_nullSingleton : NullSingletonClass μ := by
  let I := GasketIntrinsicMetric.metric
  let : NullSingletonClass GasketIntrinsicBorel.intrinsicHausdorff :=
    @Measure.nullSingletonClass_hausdorff Space I.toEMetricSpace
      (inferInstance : MeasurableSpace Space) GasketIntrinsicBorel.compatible _ exponent_pos
  unfold GasketNormalizedMeasure.normalized
  refine ⟨fun x ↦ ?_⟩
  rw [smul_apply,smul_eq_mul,measure_singleton,mul_zero]

/-- The normalized-measure intersections are null, including all finite junction points. -/
theorem cellSet_aeDisjoint (n : ℕ) :
    Pairwise fun v w : Words n ↦ AEDisjoint μ (cellSet n v) (cellSet n w) := by
  let : NullSingletonClass μ := normalized_nullSingleton
  intro v w hne
  rw [AEDisjoint]
  rcases Set.eq_empty_or_nonempty (cellSet n v ∩cellSet n w) with h | h
  · rw [h,measure_empty]
  · obtain ⟨x,hx⟩ := h
    rw [(subsingleton_iff_singleton hx).mp (cellSet_inter n hne),measure_singleton]

/-- The level-n physical cells cover exactly the n-th actual expanded copy. -/
theorem cellSet_cover (n : ℕ) : (⋃ v, cellSet n v) = GasketUnitVolume.expanded n := by
  rw [GasketUnitVolume.expanded_cover n n]
  congr 1
  funext v
  exact cellSet_eq_image n v

/-- Integrating a nonnegative profile over each physical unit cell counts its mass once. -/
theorem sum_cellSet_lintegral_le (n : ℕ) (f : Space → ℝ≥0∞) :
    (∑ v : Words n, ∫⁻ x in cellSet n v, f x ∂μ) ≤ ∫⁻ x, f x ∂μ := by
  have hm : ∀ v ∈ (Finset.univ : Finset (Words n)), NullMeasurableSet (cellSet n v) μ :=
    fun v _ ↦ (measurable_cellSet n v).nullMeasurableSet
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Words n)))
      (AEDisjoint μ on cellSet n) :=
    fun v _ w _ hne ↦ cellSet_aeDisjoint n hne
  rw [← lintegral_biUnion_finset₀ hd hm]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end BCCK.GasketUnitCellPartition
