module

public import PAM.OrderedWienerMesh

/-!
# Vanishing collisions for actual coordinate mesh tensors

The finite constant is the sum of the diagonals at the finitely many selected
coordinates. No uniform covariance bound on the model is imposed. Exact
orthogonality of distinct mesh cells gives an actual vanishing tensor error.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerMeshCollision

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The finite covariance diagonal sum of the selected tensor coordinates. -/
def diagonalSum {n : ℕ} (y : Fin n → V) : ℝ := ∑ i, N.covariance (y i) (y i)

/-- The finite selected-coordinate constant is nonnegative. -/
theorem diagonalSum_nonneg {n : ℕ} (y : Fin n → V) : 0 ≤ diagonalSum N y := by
  exact Finset.sum_nonneg (fun i _ ↦ Covariance.diag_nonneg
    (SpatialCovarianceHilbert.noise_covariance_positive N) (y i))

/-- Each selected diagonal is controlled by that finite sum. -/
theorem diagonal_le_sum {n : ℕ} (y : Fin n → V) (i : Fin n) :
    N.covariance (y i) (y i) ≤ diagonalSum N y := by
  exact Finset.single_le_sum (fun j _ ↦ Covariance.diag_nonneg
    (SpatialCovarianceHilbert.noise_covariance_positive N) (y j)) (Finset.mem_univ i)

/-- The actual repeated-cell part of the deterministic pure-tensor mesh expansion. -/
def collision {n : ℕ} (T : ℝ≥0) (m : ℕ) (a b : Fin n → ℝ≥0) (y : Fin n → V) :
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin m ↦ ¬ Function.Injective k),
    OrderedWienerTensor.pureHilbert _ (fun i ↦
      OrderedWienerMesh.row G N T m (a i) (b i) (y i) (k i))

/-- The repeated-cell part of the actual coordinate mesh has the quantitative
squared-norm bound `n² (T D)^n/m`, with a finite selected-coordinate D. -/
theorem norm_collision_sq_le {n : ℕ} (hn : 0 < n) (T : ℝ≥0) (m : ℕ) (hm : 0 < m)
    (a b : Fin n → ℝ≥0) (hab : ∀ i, a i ≤ b i) (y : Fin n → V) :
    ‖collision G N T m a b y‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ((T : ℝ) * diagonalSum N y) ^ n / (m : ℝ) := by
  apply OrderedWienerCollision.norm_collision_sum_sq_le_uniform
    (OrderedWienerFirst.Domain G N) hn hm
    (fun i j ↦ OrderedWienerMesh.row G N T m (a i) (b i) (y i) j)
    (fun i j k hjk ↦ OrderedWienerMesh.inner_row_of_ne G N T m (a i) (b i) (y i) j k hjk)
    ((T : ℝ) * diagonalSum N y) (mul_nonneg T.coe_nonneg (diagonalSum_nonneg N y))
    (fun i j ↦ OrderedWienerMesh.norm_row_sq_le_of_diagonal_le G N T m
      (a i) (b i) (hab i) (y i) _ (diagonal_le_sum N y i) j)

/-- Actual coordinate collisions can be made arbitrarily small in the original
Hilbert tensor norm. This is the mesh limit, without a density hypothesis. -/
theorem exists_small_collision {n : ℕ} (hn : 0 < n) (T : ℝ≥0)
    (a b : Fin n → ℝ≥0) (hab : ∀ i, a i ≤ b i) (y : Fin n → V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ‖collision G N T m a b y‖ < ε := by
  let A : ℝ := (n : ℝ) ^ 2 * ((T : ℝ) * diagonalSum N y) ^ n
  have he : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨k, hk⟩ := exists_nat_gt (A / ε ^ 2)
  refine ⟨k + 1, Nat.succ_pos _, ?_⟩
  have hkp : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk' : A / ε ^ 2 < ((k + 1 : ℕ) : ℝ) :=
    hk.trans_le (by exact_mod_cast Nat.le_succ k)
  have ha : A < ((k + 1 : ℕ) : ℝ) * ε ^ 2 := (div_lt_iff₀ he).mp hk'
  have hd : A / ((k + 1 : ℕ) : ℝ) < ε ^ 2 :=
    (div_lt_iff₀ hkp).mpr (by simpa only [mul_comm] using ha)
  have hb := norm_collision_sq_le G N hn T (k + 1) (Nat.succ_pos _) a b hab y
  change ‖collision G N T (k + 1) a b y‖ ^ 2 ≤ A / ((k + 1 : ℕ) : ℝ) at hb
  have hsq := hb.trans_lt hd
  nlinarith [norm_nonneg (collision G N T (k + 1) a b y)]

end PAM.OrderedWienerMeshCollision
