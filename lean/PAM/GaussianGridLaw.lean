module

public import PAM.GaussianFiniteLaw
public import PAM.GaussianIncrementIndependence
public import PAM.OrderedWienerRectangles
public import Mathlib.Probability.HasLaw

/-!
# Actual independent-coordinate laws for finite graph time grids

Time blocks are independent; spatial coordinates in one block can be correlated or degenerate.
The block square roots preserve the original signed covariance, without changing physical masses.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace PAM.GaussianGridLaw

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The original noise increment, with both endpoints retained. -/
def increment (a b : ℝ≥0) (y : V) (ω : Ω) : ℝ := N.W b y ω - N.W a y ω

/-- Any family of increments is jointly Gaussian, by finite linear coordinate maps. -/
theorem gaussian_increments {I : Type*} (a b : I → ℝ≥0) (y : I → V) :
    IsGaussianProcess (fun i ↦ increment N (a i) (b i) (y i)) μ := by
  classical
  apply N.gaussian.of_isGaussianProcess
  intro i
  refine ⟨{(b i, y i), (a i, y i)},
    { toFun := fun x ↦ x ⟨(b i, y i), by simp⟩ - x ⟨(a i, y i), by simp⟩
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }, ?_⟩
  intro ω
  rfl

/-- The entire finite increment vector is Gaussian, without injectivity of the site map. -/
theorem hasGaussianLaw_increments {I : Type*} [Fintype I]
    (a b : I → ℝ≥0) (y : I → V) :
    HasGaussianLaw (fun ω i ↦ increment N (a i) (b i) (y i) ω) μ := by
  classical
  let S : Finset I := Finset.univ
  let L : (S → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun := fun x i ↦ x ⟨i, Finset.mem_univ i⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ((gaussian_increments N a b y).hasGaussianLaw Finset.univ).map L

/-- Every increment has mean zero, including a zero-length cell. -/
theorem integral_increment (a b : ℝ≥0) (y : V) :
    (∫ ω, increment N a b y ω ∂μ) = 0 := by
  change (∫ ω, N.W b y ω - N.W a y ω ∂μ) = 0
  rw [integral_sub (N.gaussian.hasGaussianLaw_eval (b, y)).integrable
    (N.gaussian.hasGaussianLaw_eval (a, y)).integrable, N.centered, N.centered, sub_self]

/-- Disjoint time intervals have zero covariance, for arbitrary signed spatial correlations. -/
theorem covariance_increment_separated (a b c d : ℝ≥0)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (x y : V) :
    cov[increment N a b x, increment N c d y; μ] = 0 := by
  have := N.gaussian.isProbabilityMeasure
  have hm (s : ℝ≥0) (z : V) := (N.gaussian.hasGaussianLaw_eval (s, z)).memLp_two
  change cov[N.W b x - N.W a x, N.W d y - N.W c y; μ] = 0
  rw [covariance_sub_left (hm b x) (hm a x) ((hm d y).sub (hm c y)),
    covariance_sub_right (hm b x) (hm d y) (hm c y),
    covariance_sub_right (hm a x) (hm d y) (hm c y)]
  simp only [GaussianIncrementIndependence.covariance_eq_min N.W N.covariance N.gaussian
    N.centered N.moment,
    min_eq_left (show (b : ℝ) ≤ d from hbc.trans hcd),
    min_eq_left (show (b : ℝ) ≤ c from hbc),
    min_eq_left (show (a : ℝ) ≤ d from hab.trans (hbc.trans hcd)),
    min_eq_left (show (a : ℝ) ≤ c from hab.trans hbc), sub_self]

/-- A finite spatial covariance block has the original time-length normalization. -/
theorem covariance_increment (a b : ℝ≥0) (hab : a ≤ b) (x y : V) :
    cov[increment N a b x, increment N a b y; μ] =
      ((b : ℝ) - a) * N.covariance x y := by
  have := N.gaussian.isProbabilityMeasure
  have hm (s : ℝ≥0) (z : V) := (N.gaussian.hasGaussianLaw_eval (s, z)).memLp_two
  change cov[N.W b x - N.W a x, N.W b y - N.W a y; μ] = _
  rw [covariance_eq_sub ((hm b x).sub (hm a x)) ((hm b y).sub (hm a y))]
  have hzero (z : V) : (∫ ω, N.W b z ω - N.W a z ω ∂μ) = 0 :=
    integral_increment N a b z
  simp only [Pi.mul_def, Pi.sub_apply]
  rw [hzero x, hzero y, mul_zero, sub_zero]
  exact OrderedWienerRectangles.increment_cross N a b hab x y

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed spatial covariance matrix for one actual time cell. -/
def cellCovariance (t : ℕ → ℝ≥0) (y : ι → V) (k : ℕ) : Matrix ι ι ℝ :=
  fun i j ↦ ((t (k + 1) : ℝ) - t k) * N.covariance (y i) (y j)

omit [DecidableEq ι] in
/-- Positivity of a cell covariance follows from the actual noise, even when it is singular. -/
theorem posSemidef_cellCovariance (t : ℕ → ℝ≥0) (ht : Monotone t)
    (y : ι → V) (k : ℕ) : (cellCovariance N t y k).PosSemidef := by
  have := N.gaussian.isProbabilityMeasure
  have he : GaussianFiniteLaw.covarianceMatrix (μ := μ)
      (fun i ↦ increment N (t k) (t (k + 1)) (y i)) = cellCovariance N t y k := by
    ext i j
    exact covariance_increment N _ _ (ht (Nat.le_succ k)) _ _
  rw [← he]
  exact GaussianFiniteLaw.posSemidef_covarianceMatrix _
    (fun i ↦ ((N.gaussian.hasGaussianLaw_eval (t (k + 1), y i)).memLp_two).sub
      (N.gaussian.hasGaussianLaw_eval (t k, y i)).memLp_two)

/-- The actual single-cell spatial vector has a proved independent-coordinate representation. -/
theorem hasLaw_cell (t : ℕ → ℝ≥0) (ht : Monotone t) (y : ι → V) (k : ℕ) :
    HasLaw (fun ω i ↦ increment N (t k) (t (k + 1)) (y i) ω)
      ((Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
        (fun z ↦ CFC.sqrt (cellCovariance N t y k) *ᵥ z)) μ := by
  have he : GaussianFiniteLaw.covarianceMatrix (μ := μ)
      (fun i ↦ increment N (t k) (t (k + 1)) (y i)) = cellCovariance N t y k := by
    ext i j
    exact covariance_increment N _ _ (ht (Nat.le_succ k)) _ _
  rw [← he]
  exact GaussianFiniteLaw.hasLaw_sqrt_pi _
    (hasGaussianLaw_increments N (fun _ ↦ t k) (fun _ ↦ t (k + 1)) y)
    (fun i ↦ integral_increment N _ _ _)

omit [Fintype ι] [DecidableEq ι] in
/-- All spatial blocks on disjoint adjacent cells are independent as vectors. -/
theorem iIndepFun_cells (t : ℕ → ℝ≥0) (ht : Monotone t) (y : ι → V) (m : ℕ) :
    iIndepFun (fun k : Fin m ↦ fun ω i ↦ increment N (t k) (t (k + 1)) (y i) ω) μ := by
  have hG := gaussian_increments N
    (fun p : (k : Fin m) × ι ↦ t p.1) (fun p ↦ t (p.1 + 1)) (fun p ↦ y p.2)
  apply hG.iIndepFun_of_covariance_eq_zero
  · intro k i
    exact (N.measurable _ _).sub (N.measurable _ _) |>.aemeasurable
  · intro k l hkl i j
    rcases lt_or_gt_of_ne hkl with h | h
    · exact covariance_increment_separated N _ _ _ _ (ht (Nat.le_succ _))
        (ht (by exact_mod_cast h)) (ht (Nat.le_succ _)) _ _
    · rw [covariance_comm]
      exact covariance_increment_separated N _ _ _ _ (ht (Nat.le_succ _))
        (ht (by exact_mod_cast h)) (ht (Nat.le_succ _)) _ _

/-- The full actual array law is the product of the proved cell laws. -/
theorem hasLaw_cells (t : ℕ → ℝ≥0) (ht : Monotone t) (y : ι → V) (m : ℕ) :
    HasLaw (fun ω (k : Fin m) i ↦ increment N (t k) (t (k + 1)) (y i) ω)
      (Measure.pi (fun k : Fin m ↦
        (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
          (fun z ↦ CFC.sqrt (cellCovariance N t y k) *ᵥ z))) μ :=
  (iIndepFun_cells N t ht y m).hasLaw_pi (fun k ↦ hasLaw_cell N t ht y k)

/-- The full graph grid is represented by independent standard Gaussian coordinates.
Each square root acts only within its original time cell. -/
theorem hasLaw_independent_representation (t : ℕ → ℝ≥0) (ht : Monotone t)
    (y : ι → V) (m : ℕ) :
    HasLaw (fun ω (k : Fin m) i ↦ increment N (t k) (t (k + 1)) (y i) ω)
      ((Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : ι ↦ gaussianReal 0 1))).map
        (fun z (k : Fin m) ↦ CFC.sqrt (cellCovariance N t y k) *ᵥ z k)) μ := by
  rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
  exact hasLaw_cells N t ht y m

end PAM.GaussianGridLaw
