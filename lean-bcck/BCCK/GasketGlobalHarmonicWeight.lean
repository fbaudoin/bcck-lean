module
public import BCCK.GasketHarmonicMeshWeight
public import BCCK.GasketEnergyZeroExtension

/-! # A bounded harmonic interpolation of truncated intrinsic distance on the infinite gasket -/

@[expose] public section
open Set Function
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketGlobalHarmonicWeight
open GasketDilationSpace GasketInfinitePaths GasketIntrinsicMetric GasketCompactSet
open GasketSpatialCovers GasketAddresses GasketMeshWords GasketHarmonicMeshWeight
open GasketEnergyZeroExtension GasketContinuousEnergy GasketHarmonicApproximation

local notation "d" => distance

/-- The uniform intrinsic diameter bound for each literal unit-scale cell. -/
def diameterBound : ℝ := 16*(Metric.diam (compact : Set Plane))^2

theorem diameterBound_nonneg : 0 ≤ diameterBound := by unfold diameterBound; positivity

/-- The prescribed values on actual physical unit-cell vertices. -/
def clippedDistance (x : Space) (L : ℝ) (y : Space) : ℝ := min L (d x y)

theorem clipped_range (x : Space) {L : ℝ} (hL : 0 ≤ L) (y : Space) :
    clippedDistance x L y ∈ Icc 0 L :=
  ⟨le_min hL ENNReal.toReal_nonneg,min_le_left _ _⟩

theorem clipped_contraction (x : Space) (L : ℝ) (y z : Space) :
    |clippedDistance x L y-clippedDistance x L z| ≤ d y z := by
  have hχ : LipschitzWith 1 (fun t : ℝ ↦ min L t) := LipschitzWith.id.const_min L
  have h := hχ.dist_le_mul (d x y) (d x z)
  have he : |d x y-d x z| ≤ d y z := by
    have hp := distance_triangle x y z
    have hq := distance_triangle x z y
    rw [distance_comm z y] at hq
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact (show |clippedDistance x L y-clippedDistance x L z| ≤ |d x y-d x z| by
    simpa only [clippedDistance,Real.dist_eq,NNReal.coe_one,one_mul] using h).trans he

/-- Each finite restriction is interpolated on the literal depth-n mesh of the n-th expansion. -/
def onCopy (x : Space) (L : ℝ) (n : ℕ) : C(Compact,ℝ) :=
  (interpolate n (GasketInfiniteEnergy.sample (clippedDistance x L) (n:ℤ))).value

private theorem onCopy_step (x : Space) (L : ℝ) (n : ℕ) (y : Compact) :
    onCopy x L (n+1) (GasketCellGluing.cell 0 y) = onCopy x L n y := by
  rw [onCopy,interpolate_child,Nat.cast_succ,GasketInfiniteEnergy.sample_succ_zero,onCopy]

private theorem onCopy_agrees_of_le (x : Space) (L : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (y z : Compact) (h : dilation (n:ℤ) (inclusion y) = dilation (m:ℤ) (inclusion z)) :
    onCopy x L n y = onCopy x L m z := by
  induction hnm generalizing z with
  | refl =>
    have he := GasketEnergyZeroExtension.inclusion_injective ((dilation (n:ℤ)).injective h)
    rw [he]
  | @step m hnm ih =>
    obtain ⟨w,hw⟩ := GasketMetricComparison.enlarge n m hnm y
    have hz : z = GasketCellGluing.cell 0 w := by
      apply GasketEnergyZeroExtension.inclusion_injective
      apply (dilation ((m+1:ℕ):ℤ)).injective
      rw [← h,Nat.cast_succ,step_position,hw]
    rw [hz,onCopy_step]
    exact ih w hw.symm

theorem onCopy_agrees (x : Space) (L : ℝ) (n m : ℕ)
    (y z : Compact) (h : dilation (n:ℤ) (inclusion y) = dilation (m:ℤ) (inclusion z)) :
    onCopy x L n y = onCopy x L m z := by
  rcases le_total n m with hnm | hmn
  · exact onCopy_agrees_of_le x L hnm y z h
  · exact (onCopy_agrees_of_le x L hmn z y h.symm).symm

/-- The finite harmonic restrictions agree, defining the literal global weight. -/
def weight (x : Space) (L : ℝ) (y : Space) : ℝ :=
  onCopy x L (exists_cell y).choose (exists_cell y).choose_spec.choose

theorem weight_onCopy (x : Space) (L : ℝ) (n : ℕ) (y : Compact) :
    weight x L (dilation (n:ℤ) (inclusion y)) = onCopy x L n y := by
  rw [weight]
  apply onCopy_agrees
  exact (exists_cell (dilation (n:ℤ) (inclusion y))).choose_spec.choose_spec

theorem continuous_weight (x : Space) (L : ℝ) : Continuous (weight x L) :=
  GasketInfiniteEnergyClosed.continuous_of_restrictions _
    (fun n ↦ ⟨onCopy x L n,weight_onCopy x L n⟩)

/-- The exact physical unit cell at depth n in the n-th expansion. -/
def unitCell (n : ℕ) (v : Words n) (z : Compact) : Space :=
  dilation (n:ℤ) (cellMap n v z)

theorem continuous_unitCell (n : ℕ) (v : Words n) : Continuous (unitCell n v) :=
  (lipschitz_dilation (n:ℤ)).continuous.comp (continuous_cellMap n v)

theorem unitCell_distance (n : ℕ) (v : Words n) (y z : Compact) :
    d (unitCell n v y) (unitCell n v z) ≤ diameterBound := by
  unfold unitCell
  rw [distance_dilation,zpow_natCast]
  calc
    _ ≤ (2:ℝ)^n * (diameterBound * (1/2:ℝ)^n) :=
      mul_le_mul_of_nonneg_left (intrinsic_cellMap_le n v y z) (by positivity)
    _ = _ := by rw [mul_left_comm,← mul_pow]; norm_num

/-- Dimensionless data pulled back from the actual vertices on one physical unit cell. -/
def cellData (x : Space) (L : ℝ) (n : ℕ) (v : Words n) : Plane → ℝ :=
  GasketInfiniteEnergy.sample (clippedDistance x L) (n:ℤ) ∘ word (extension v) n

theorem cellData_at (x : Space) (L : ℝ) (n : ℕ) (v : Words n) (z : Compact) :
    cellData x L n v z.val = clippedDistance x L (unitCell n v z) := by
  exact GasketInfiniteEnergy.sample_at (clippedDistance x L) (n:ℤ)
    ⟨word (extension v) n z.val,word_mem (extension v) n z.property⟩

/-- The global weight restricted to a literal unit cell is exactly the selected harmonic extension. -/
theorem weight_unitCell (x : Space) (L : ℝ) (n : ℕ) (v : Words n) (z : Compact) :
    weight x L (unitCell n v z) = (harmonic (cellData x L n v)).value z := by
  unfold unitCell
  rw [← inclusion_cellWord,weight_onCopy,onCopy,interpolate_word,cellData]

theorem weight_vertex (x : Space) (L : ℝ) (n : ℕ) (v : Words n) (i : Fin 3) :
    weight x L (unitCell n v (GasketCellGluing.corner i)) =
      clippedDistance x L (unitCell n v (GasketCellGluing.corner i)) := by
  rw [weight_unitCell, (harmonic (cellData x L n v)).boundary i]
  exact cellData_at x L n v (GasketCellGluing.corner i)

theorem unitCell_cover (x : Space) : ∃ (n : ℕ) (v : Words n) (z : Compact), unitCell n v z = x := by
  obtain ⟨n,y,hy⟩ := exists_cell x
  obtain ⟨v,z,hz⟩ := GasketLocalResistance.compact_cover n y
  exact ⟨n,v,z,(congrArg (dilation (n:ℤ)) hz).trans hy⟩

end BCCK.GasketGlobalHarmonicWeight
