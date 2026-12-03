module

public import PAM.OrderedWienerFirst
public import PAM.OrderedWienerCollision
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact coordinate cutoff subdivision on uniform time meshes

Clipping each endpoint into a mesh cell gives an ordered interval inside that
cell, including inactive degenerate cells. Coordinate cutoff subdivision is
exact in the original deterministic covariance Hilbert space. Orthogonality
and the physical covariance energy then give the small-cell bound used in
chronological tensor density.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerMesh

/-- An endpoint clipped into a deterministic closed cell. -/
def clamp (l r s : ℝ≥0) : ℝ≥0 := max l (min s r)

/-- A clipped endpoint lies to the right of the original cell's left endpoint. -/
theorem le_clamp (l r s : ℝ≥0) : l ≤ clamp l r s := le_max_left _ _

/-- A clipped endpoint lies to the left of the original cell's right endpoint. -/
theorem clamp_le (l r s : ℝ≥0) (hlr : l ≤ r) : clamp l r s ≤ r :=
  max_le hlr (min_le_right _ _)

/-- Endpoint clipping preserves interval order. -/
theorem clamp_mono (l r : ℝ≥0) : Monotone (clamp l r) :=
  fun _ _ h ↦ max_le_max_left _ (min_le_min_right _ h)

/-- Clipped intervals are precisely the actual intersection with the cell. -/
theorem Ioc_clamp (l r a b : ℝ≥0) (hlr : l ≤ r) :
    Ioc (clamp l r a) (clamp l r b) = Ioc a b ∩ Ioc l r := by
  ext s
  constructor
  · rintro ⟨ha, hb⟩
    have hls : l < s := lt_of_le_of_lt (le_clamp l r a) ha
    have hsr : s ≤ r := hb.trans (clamp_le l r b hlr)
    have has : a < s := by
      have hm : min a r < s := lt_of_le_of_lt (le_max_right _ _) ha
      rcases min_lt_iff.mp hm with h | h
      · exact h
      · exact False.elim ((not_lt_of_ge hsr) h)
    have hsb : s ≤ b := by
      have hmin : s ≤ min b r := by
        by_contra h
        have hmax : max l (min b r) < s := max_lt hls (lt_of_not_ge h)
        exact (not_lt_of_ge hb) hmax
      exact hmin.trans (min_le_left _ _)
    exact ⟨⟨has, hsb⟩, hls, hsr⟩
  · rintro ⟨⟨ha, hb⟩, hl, hr⟩
    exact ⟨max_lt hl (lt_of_le_of_lt (min_le_left _ _) ha),
      le_trans (le_min hb hr) (le_max_right _ _)⟩

/-- Clipping an arbitrary additive-valued function is a difference of two
truncated endpoint values, plus its original left endpoint value. -/
theorem apply_clamp {E : Type*} [AddCommGroup E] (F : ℝ≥0 → E)
    (l r a : ℝ≥0) (hlr : l ≤ r) :
    F (clamp l r a) = F l + F (min a r) - F (min a l) := by
  by_cases hal : a ≤ l
  · rw [clamp, min_eq_left (hal.trans hlr), max_eq_left hal, min_eq_left hal]
    abel
  · have hla : l ≤ a := le_of_not_ge hal
    rw [clamp, max_eq_right (le_min hla hlr), min_eq_right hla]
    abel

/-- Telescoping the clipped increments is exact on any finite monotone grid. -/
theorem sum_clamp_increments {E : Type*} [AddCommGroup E] (F : ℝ≥0 → E)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) (ht0 : t 0 = 0)
    (a b : ℝ≥0) (ha : a ≤ t m) (hb : b ≤ t m) :
    (∑ j ∈ Finset.range m,
      (F (clamp (t j) (t (j + 1)) b) - F (clamp (t j) (t (j + 1)) a))) =
      F b - F a := by
  have he (j : ℕ) :
      F (clamp (t j) (t (j + 1)) b) - F (clamp (t j) (t (j + 1)) a) =
        (F (min b (t (j + 1))) - F (min b (t j))) -
          (F (min a (t (j + 1))) - F (min a (t j))) := by
    rw [apply_clamp F _ _ _ (ht (Nat.le_succ j)),
      apply_clamp F _ _ _ (ht (Nat.le_succ j))]
    abel
  simp_rw [he]
  rw [Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun j ↦ F (min b (t j))) m,
    Finset.sum_range_sub (fun j ↦ F (min a (t j))) m,
    ht0, min_eq_left hb, min_eq_left ha]
  simp only [min_zero]
  abel

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Adjacent deterministic physical coordinate intervals add exactly. -/
theorem cutoff_add (a b c : ℝ≥0) (hab : a ≤ b) (hbc : b ≤ c) (y : V) :
    OrderedWienerFirst.cutoff G N a b y + OrderedWienerFirst.cutoff G N b c y =
      OrderedWienerFirst.cutoff G N a c y := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := by
    apply disjoint_left.mpr
    intro s hs ht
    exact (not_lt_of_ge hs.2) ht.1
  have he := indicatorConstLp_disjoint_union (p := (2 : ℝ≥0∞))
    (measurableSet_Ioc (a := a) (b := b)) (measurableSet_Ioc (a := b) (b := c))
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) hd
    (CoordinateNoiseIntegral.vector G N y)
  simpa only [OrderedWienerFirst.cutoff, Ioc_union_Ioc_eq_Ioc hab hbc] using he.symm

/-- A coordinate interval is a difference of its two original zero-based cutoffs. -/
theorem cutoff_eq_sub (a b : ℝ≥0) (hab : a ≤ b) (y : V) :
    OrderedWienerFirst.cutoff G N a b y =
      OrderedWienerFirst.cutoff G N 0 b y - OrderedWienerFirst.cutoff G N 0 a y := by
  have he := cutoff_add G N 0 a b bot_le hab y
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he)

/-- Subdivision into clipped cell intervals exactly recovers the original
coordinate cutoff; no stochastic approximation is assumed. -/
theorem sum_cutoff_clamp (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ)
    (ht0 : t 0 = 0) (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ t m) (y : V) :
    (∑ j : Fin m, OrderedWienerFirst.cutoff G N
      (clamp (t j) (t (j.val + 1)) a) (clamp (t j) (t (j.val + 1)) b) y) =
      OrderedWienerFirst.cutoff G N a b y := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ OrderedWienerFirst.cutoff G N
    (clamp (t j) (t (j + 1)) a) (clamp (t j) (t (j + 1)) b) y) m]
  simp_rw [cutoff_eq_sub G N _ _ (clamp_mono _ _ hab)]
  rw [sum_clamp_increments (fun s ↦ OrderedWienerFirst.cutoff G N 0 s y)
    t ht m ht0 a b (hab.trans hb) hb, cutoff_eq_sub G N a b hab]

/-- Uniform mesh time, with the original nonnegative Lebesgue time coordinate. -/
def grid (T : ℝ≥0) (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) * (T / (m : ℝ≥0))

/-- Uniform mesh times are monotone, including a zero horizon. -/
theorem monotone_grid (T : ℝ≥0) (m : ℕ) : Monotone (grid T m) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)

@[simp]
theorem grid_zero (T : ℝ≥0) (m : ℕ) : grid T m 0 = 0 := by simp [grid]

/-- The positive finite uniform mesh ends at its original horizon. -/
theorem grid_last (T : ℝ≥0) (m : ℕ) (hm : 0 < m) : grid T m m = T := by
  unfold grid
  exact mul_div_cancel₀ T (by exact_mod_cast Nat.ne_zero_of_lt hm)

/-- Every mesh cell has exactly its uniform real length. -/
theorem grid_gap (T : ℝ≥0) (m j : ℕ) :
    ((grid T m (j + 1) : ℝ) - grid T m j) = (T : ℝ) / m := by
  simp only [grid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  ring

/-- The actual finite mesh row of a physical-coordinate interval. -/
def row (T : ℝ≥0) (m : ℕ) (a b : ℝ≥0) (y : V) (j : Fin m) :
    OrderedWienerFirst.Domain G N :=
  OrderedWienerFirst.cutoff G N
    (clamp (grid T m j) (grid T m (j.val + 1)) a)
    (clamp (grid T m j) (grid T m (j.val + 1)) b) y

/-- The finite actual uniform-mesh row exactly sums to the original cutoff. -/
theorem sum_row (T : ℝ≥0) (m : ℕ) (hm : 0 < m) (a b : ℝ≥0)
    (hab : a ≤ b) (hb : b ≤ T) (y : V) :
    (∑ j : Fin m, row G N T m a b y j) = OrderedWienerFirst.cutoff G N a b y := by
  apply sum_cutoff_clamp G N (grid T m) (monotone_grid T m) m (grid_zero T m) a b hab
  simpa only [grid_last T m hm] using hb

/-- Different mesh cells in one coordinate row are orthogonal, including
zero-duration cells and covariance-null coordinates. -/
theorem inner_row_of_ne (T : ℝ≥0) (m : ℕ) (a b : ℝ≥0) (y : V)
    (j k : Fin m) (hjk : j ≠ k) :
    inner ℝ (row G N T m a b y j) (row G N T m a b y k) = 0 := by
  have hsep (j k : Fin m) (h : j < k) :
      clamp (grid T m j) (grid T m (j.val + 1)) b ≤
        clamp (grid T m k) (grid T m (k.val + 1)) a :=
    (clamp_le _ _ _ (monotone_grid T m (Nat.le_succ _))).trans
      ((monotone_grid T m (Nat.succ_le_of_lt h)).trans (le_clamp _ _ _))
  rcases lt_or_gt_of_ne hjk with h | h
  · exact OrderedWienerFirst.inner_cutoff_of_separated G N _ _ _ _ (hsep j k h) _ _
  · rw [real_inner_comm]
    exact OrderedWienerFirst.inner_cutoff_of_separated G N _ _ _ _ (hsep k j h) _ _

/-- Every clipped coordinate cell has at most its original covariance diagonal
times the uniform mesh length. There is no global diagonal-bound premise. -/
theorem norm_row_sq_le (T : ℝ≥0) (m : ℕ) (a b : ℝ≥0) (hab : a ≤ b)
    (y : V) (j : Fin m) :
    ‖row G N T m a b y j‖ ^ 2 ≤ ((T : ℝ) / m) * N.covariance y y := by
  change ‖OrderedWienerFirst.cutoff G N _ _ y‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, OrderedWienerFirst.inner_cutoff_same G N _ _
    (clamp_mono _ _ hab)]
  have hd : 0 ≤ N.covariance y y := Covariance.diag_nonneg
    (SpatialCovarianceHilbert.noise_covariance_positive N) y
  apply mul_le_mul_of_nonneg_right _ hd
  have hl : (grid T m j : ℝ) ≤ clamp (grid T m j) (grid T m (j.val + 1)) a := by
    exact_mod_cast le_clamp (grid T m j) (grid T m (j.val + 1)) a
  have hr : (clamp (grid T m j) (grid T m (j.val + 1)) b : ℝ) ≤
      grid T m (j.val + 1) := by
    exact_mod_cast clamp_le (grid T m j) (grid T m (j.val + 1)) b
      (monotone_grid T m (Nat.le_succ _))
  rw [← grid_gap T m j.val]
  linarith

/-- A finite chosen family of coordinates gives a finite uniform cell energy
constant, without adding a bounded covariance-diagonal hypothesis to the model. -/
theorem norm_row_sq_le_of_diagonal_le (T : ℝ≥0) (m : ℕ) (a b : ℝ≥0)
    (hab : a ≤ b) (y : V) (D : ℝ) (hD : N.covariance y y ≤ D) (j : Fin m) :
    ‖row G N T m a b y j‖ ^ 2 ≤ ((T : ℝ) * D) / m := by
  calc
    _ ≤ ((T : ℝ) / m) * N.covariance y y := norm_row_sq_le G N T m a b hab y j
    _ ≤ ((T : ℝ) / m) * D := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by ring

end PAM.OrderedWienerMesh
