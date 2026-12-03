module
public import BCCK.GasketHarmonicWeightBounds
public import BCCK.GasketPhysicalCellEnergy
public import BCCK.GasketUnitCellMass
public import BCCK.GasketEnergyDensity
public import BCCK.GasketPathDilation

/-! # Genuine dyadic gasket cells and their harmonic distance profiles -/

@[expose] public section
open Set Function MeasureTheory
open scoped BigOperators ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketDyadicCellPartition
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketIntrinsicMetric
open GasketGlobalHarmonicWeight GasketHarmonicWeightBounds GasketUnitCellPartition
open GasketPhysicalCellEnergy GasketPathDilation GasketEnergyDensity
open GasketContinuousEnergy GasketNormalizedMeasure

local notation "μ" => normalized

/-- The continuous pullback of a genuine ambient function along an integer dilation. -/
def pull (m : ℤ) (f : C(Space,ℝ)) : C(Space,ℝ) :=
  ⟨f ∘ dilation m, f.continuous.comp (continuous_dilation m)⟩

/-- The physical cell with lengths multiplied by (2^m). -/
def scaledCell (m : ℤ) (n : ℕ) (v : Words n) (z : Compact) : Space :=
  dilation m (unitCell n v z)

def scaledCellSet (m : ℤ) (n : ℕ) (v : Words n) : Set Space := range (scaledCell m n v)

theorem scaledCellSet_eq_image (m : ℤ) (n : ℕ) (v : Words n) :
    scaledCellSet m n v = dilation m '' cellSet n v := by
  exact range_comp (dilation m) (unitCell n v)

theorem measurable_scaledCellSet (m : ℤ) (n : ℕ) (v : Words n) :
    MeasurableSet (scaledCellSet m n v) := by
  rw [scaledCellSet_eq_image]
  exact (dilation m).measurableSet_image.mpr (measurable_cellSet n v)

theorem scaledCellSet_cover (m : ℤ) (n : ℕ) :
    (⋃ v, scaledCellSet m n v) = dilation m '' GasketUnitVolume.expanded n := by
  simp_rw [scaledCellSet_eq_image]
  rw [← image_iUnion,cellSet_cover]

theorem scaledCellSet_mass (m : ℤ) (n : ℕ) (v : Words n) :
    μ (scaledCellSet m n v) = ENNReal.ofReal ((3:ℝ)^m)* μ (cellSet n v) := by
  rw [scaledCellSet_eq_image,image_mass]

theorem scaledCellSet_aeDisjoint (m : ℤ) (n : ℕ) :
    Pairwise fun v w : Words n ↦ AEDisjoint μ (scaledCellSet m n v) (scaledCellSet m n w) := by
  intro v w hvw
  unfold AEDisjoint
  rw [scaledCellSet_eq_image,scaledCellSet_eq_image,← image_inter (dilation m).injective,image_mass]
  have h := cellSet_aeDisjoint n hvw
  unfold AEDisjoint at h
  rw [h,mul_zero]

theorem sum_scaledCellSet_lintegral_le (m : ℤ) (n : ℕ) (f : Space → ℝ≥0∞) :
    (∑ v : Words n, ∫⁻ x in scaledCellSet m n v, f x ∂μ) ≤ ∫⁻ x, f x ∂μ := by
  have hm : ∀ v ∈ (Finset.univ : Finset (Words n)), NullMeasurableSet (scaledCellSet m n v) μ :=
    fun v _ ↦ (measurable_scaledCellSet m n v).nullMeasurableSet
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Words n)))
      (AEDisjoint μ on scaledCellSet m n) :=
    fun v _ w _ hne ↦ scaledCellSet_aeDisjoint m n hne
  rw [← lintegral_biUnion_finset₀ hd hm]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem energy_eq_iSup_scaled_sum (m : ℤ) (f : C(Space,ℝ)) :
    GasketInfiniteEnergy.energy f = ⨆ n : ℕ, ∑ v : Words n,
      ENNReal.ofReal ((5/3:ℝ)^(-m))*formEnergy (restriction (pull m f) n v) := by
  have hp : GasketInfiniteEnergy.energy (pull m f) =
      ENNReal.ofReal ((5/3:ℝ)^m)*GasketInfiniteEnergy.energy f :=
    GasketInfiniteEnergy.energy_dilation f m
  simp_rw [← Finset.mul_sum]
  rw [← ENNReal.mul_iSup,← energy_eq_iSup_sum,hp,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  rw [← zpow_add₀ (by norm_num : (5/3:ℝ) ≠ 0),neg_add_cancel,zpow_zero,ENNReal.ofReal_one,one_mul]

/-- At physical scale (2^m), interpolate the dimensionless capped intrinsic distance at mesh corners. -/
def scaledWeight (m : ℤ) (x : Space) (L : ℝ) : C(Space,ℝ) :=
  pull (-m) ⟨weight (dilation (-m) x) L,continuous_weight _ _⟩

theorem scaledWeight_range (m : ℤ) (x y : Space) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ scaledWeight m x L y ∧ scaledWeight m x L y ≤ L :=
  weight_range (dilation (-m) x) hL (dilation (-m) y)

theorem scaledWeight_separation (m : ℤ) (x y : Space) (L : ℝ) (hL : 0 ≤ L) :
    min L ((2:ℝ)^(-m)*distance x y)-2*diameterBound ≤
      scaledWeight m x L y-scaledWeight m x L x := by
  rw [← distance_dilation]
  exact weight_separation _ _ _ hL

theorem scaledWeight_restriction (m : ℤ) (x : Space) (L : ℝ) (n : ℕ) (v : Words n) :
    restriction (pull m (scaledWeight m x L)) n v = cellProfile (dilation (-m) x) L n v := by
  ext z
  change weight (dilation (-m) x) L (dilation (-m) (dilation m (unitCell n v z))) =
    weight (dilation (-m) x) L (unitCell n v z)
  rw [dilation_inverse]

theorem scaledWeight_cell_energy (m : ℤ) (x : Space) (L : ℝ) (n : ℕ) (v : Words n) :
    formEnergy (restriction (pull m (scaledWeight m x L)) n v) ≤
      ENNReal.ofReal (3*diameterBound^2) := by
  rw [scaledWeight_restriction]
  exact cellProfile_energy_le _ _ _ _

theorem scaledWeight_cell_oscillation (m : ℤ) (x : Space) (L : ℝ) (n : ℕ) (v : Words n)
    (y z : Compact) :
    |scaledWeight m x L (scaledCell m n v y)-scaledWeight m x L (scaledCell m n v z)| ≤ diameterBound := by
  change |restriction (pull m (scaledWeight m x L)) n v y -
    restriction (pull m (scaledWeight m x L)) n v z| ≤ _
  rw [scaledWeight_restriction]
  exact cellProfile_oscillation _ _ _ _ _ _

end BCCK.GasketDyadicCellPartition
