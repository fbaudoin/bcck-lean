module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Dyadic rounding for continuous path construction

The rounding points approach time from the left and their parent indices differ
by at most one dyadic edge. These deterministic facts retain time zero exactly.
-/

@[expose] public section

open Filter
open scoped NNReal Topology BigOperators

noncomputable section

namespace PAM.DyadicPathExtension

/-- The nonnegative dyadic grid point. -/
def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- Dyadic index at or immediately before the given nonnegative time. -/
def index (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(2 : ℝ≥0) ^ n * t⌋₊

/-- Dyadic approximation from the left. -/
def roundTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 := grid n (index n t)

/-- A rounded time never lies in the future. -/
theorem roundTime_le (n : ℕ) (t : ℝ≥0) : roundTime n t ≤ t := by
  dsimp [roundTime, grid, index]
  rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ n)]
  simpa only [mul_comm] using Nat.floor_le (show (0 : ℝ≥0) ≤ 2 ^ n * t from bot_le)

/-- The original time is less than one grid width after its approximation. -/
theorem lt_roundTime_add (n : ℕ) (t : ℝ≥0) :
    t < roundTime n t + (2 : ℝ≥0)⁻¹ ^ n := by
  have h := Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * t)
  dsimp [roundTime, grid, index]
  rw [inv_pow, ← one_div, ← add_div]
  apply (lt_div_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ n)).mpr
  simpa only [mul_comm] using h

/-- Left dyadic approximations converge to the original time. -/
theorem tendsto_roundTime (t : ℝ≥0) : Tendsto (fun n ↦ roundTime n t) atTop (𝓝 t) := by
  apply tendsto_order.2
  constructor
  · intro a hat
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlt : ∀ᶠ n : ℕ in atTop, (2 : ℝ≥0)⁻¹ ^ n < t - a :=
      hpow.eventually (eventually_lt_nhds (tsub_pos_iff_lt.mpr hat))
    filter_upwards [hlt] with n hn
    have ht := lt_roundTime_add n t
    have ha : a ≤ t := hat.le
    exact lt_of_not_ge (fun hna ↦ by
      have hbad : t < t := calc
        t < roundTime n t + (2 : ℝ≥0)⁻¹ ^ n := ht
        _ ≤ a + (2 : ℝ≥0)⁻¹ ^ n := by gcongr
        _ < a + (t - a) := by gcongr
        _ = t := add_tsub_cancel_of_le ha
      exact lt_irrefl t hbad)
  · intro a hta
    exact Eventually.of_forall (fun n ↦ (roundTime_le n t).trans_lt hta)

/-- At the next dyadic scale the index is one of the two children of its parent. -/
theorem index_succ (n : ℕ) (t : ℝ≥0) :
    index (n + 1) t = 2 * index n t ∨ index (n + 1) t = 2 * index n t + 1 := by
  have hlo := Nat.floor_le (show (0 : ℝ≥0) ≤ 2 ^ n * t from bot_le)
  have hhi := Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * t)
  have he : (2 : ℝ≥0) ^ (n + 1) * t = 2 * (2 ^ n * t) := by rw [pow_succ]; ring
  have hl : 2 * index n t ≤ index (n + 1) t := by
    apply Nat.le_floor
    change ((2 * ⌊2 ^ n * t⌋₊ : ℕ) : ℝ≥0) ≤ _
    push_cast
    rw [he]
    exact mul_le_mul_of_nonneg_left hlo bot_le
  have hu : index (n + 1) t < 2 * index n t + 2 := by
    apply Nat.floor_lt (show (0 : ℝ≥0) ≤ 2 ^ (n + 1) * t from bot_le) |>.mpr
    push_cast
    rw [he]
    dsimp [index]
    calc
      2 * (2 ^ n * t) < 2 * (↑⌊2 ^ n * t⌋₊ + 1) := by gcongr
      _ = _ := by ring
  omega

/-- The parent grid point is exactly its even-index child. -/
theorem grid_double (n k : ℕ) : grid (n + 1) (2 * k) = grid n k := by
  dsimp [grid]
  push_cast
  rw [pow_succ]
  field_simp

/-- On a bounded time horizon, rounded indices stay within its finite grid. -/
theorem index_le (n m : ℕ) {t : ℝ≥0} (ht : t ≤ m) : index n t ≤ m * 2 ^ n := by
  apply Nat.floor_le_of_le
  push_cast
  calc
    (2 : ℝ≥0) ^ n * t ≤ 2 ^ n * m := by gcongr
    _ = _ := mul_comm _ _

/-- Successive rounded values differ by at most one fine-grid increment. -/
theorem rounded_step_dist (f : ℝ≥0 → ℝ) (r C : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (m : ℕ) (hb : ∀ n k, k ≤ m * 2 ^ n →
      dist (f (grid n (k + 1))) (f (grid n k)) ≤ C * r ^ n)
    {t : ℝ≥0} (ht : t ≤ m) (n : ℕ) :
    dist (f (roundTime n t)) (f (roundTime (n + 1) t)) ≤ (C * r) * r ^ n := by
  rcases index_succ n t with h | h
  · simp only [roundTime, h, grid_double, dist_self]
    positivity
  · have hk : 2 * index n t ≤ m * 2 ^ (n + 1) := by
      have hidx := index_le n m ht
      calc
        2 * index n t ≤ 2 * (m * 2 ^ n) := Nat.mul_le_mul_left 2 hidx
        _ = m * 2 ^ (n + 1) := by rw [pow_succ]; ring
    have hbd := hb (n + 1) (2 * index n t) hk
    simpa only [roundTime, h, grid_double, pow_succ, mul_assoc, mul_comm r,
      dist_comm] using hbd

/-- A dyadic regularity condition on each bounded horizon. -/
def Regular (f : ℝ≥0 → ℝ) (r : ℝ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n k, k ≤ m * 2 ^ n →
    dist (f (grid n (k + 1))) (f (grid n k)) ≤ C * r ^ n

/-- The path obtained as the limit of dyadic approximations from the left. -/
def limitPath (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun n ↦ f (roundTime n t))

/-- Actual dyadic values are Cauchy under the adjacent-increment regularity condition. -/
theorem cauchy_rounded (f : ℝ≥0 → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : Regular f r) (t : ℝ≥0) : CauchySeq (fun n ↦ f (roundTime n t)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge t
  obtain ⟨C, hC, hb⟩ := hf m
  exact cauchySeq_of_le_geometric r (C * r) hr1
    (rounded_step_dist f r C hC hr0 m hb hm)

/-- The dyadic limit is an actual limit at every time. -/
theorem tendsto_limitPath (f : ℝ≥0 → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : Regular f r) (t : ℝ≥0) :
    Tendsto (fun n ↦ f (roundTime n t)) atTop (𝓝 (limitPath f t)) :=
  (cauchy_rounded f hr0 hr1 hf t).tendsto_limUnder

/-- Quantitative uniform tail bound on any fixed bounded time horizon. -/
theorem dist_rounded_limit (f : ℝ≥0 → ℝ) {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : Regular f r) (hC : 0 ≤ C) (m : ℕ)
    (hb : ∀ n k, k ≤ m * 2 ^ n →
      dist (f (grid n (k + 1))) (f (grid n k)) ≤ C * r ^ n)
    {t : ℝ≥0} (ht : t ≤ m) (n : ℕ) :
    dist (f (roundTime n t)) (limitPath f t) ≤ (C * r) * r ^ n / (1 - r) :=
  dist_le_of_le_geometric_of_tendsto r (C * r) hr1
    (rounded_step_dist f r C hC hr0 m hb ht) (tendsto_limitPath f hr0 hr1 hf t) n

/-- A one-mesh time displacement changes its rounded index by at most one. -/
theorem index_le_add_one_of_lt (n : ℕ) {u t : ℝ≥0}
    (hut : u < t + (2 : ℝ≥0)⁻¹ ^ n) : index n u ≤ index n t + 1 := by
  apply Nat.le_of_lt_succ
  apply Nat.floor_lt (show (0 : ℝ≥0) ≤ 2 ^ n * u from bot_le) |>.mpr
  push_cast
  have hh := Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * t)
  dsimp [index]
  calc
    (2 : ℝ≥0) ^ n * u < 2 ^ n * (t + 2⁻¹ ^ n) := by gcongr
    _ = 2 ^ n * t + 1 := by rw [mul_add, ← mul_pow]; norm_num
    _ < ↑⌊2 ^ n * t⌋₊ + 1 + 1 := by gcongr
    _ = _ := by ring

/-- Nearby dyadic rounded values have at most one controlled grid increment between them. -/
theorem dist_rounded_near (f : ℝ≥0 → ℝ) (r C : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (m n : ℕ) (hb : ∀ k, k ≤ m * 2 ^ n →
      dist (f (grid n (k + 1))) (f (grid n k)) ≤ C * r ^ n)
    {u t : ℝ≥0} (hu : u ≤ m) (ht : t ≤ m)
    (hut : u < t + 2⁻¹ ^ n) (htu : t < u + 2⁻¹ ^ n) :
    dist (f (roundTime n u)) (f (roundTime n t)) ≤ C * r ^ n := by
  have h₁ := index_le_add_one_of_lt n hut
  have h₂ := index_le_add_one_of_lt n htu
  have he : index n u = index n t ∨ index n u = index n t + 1 ∨
      index n t = index n u + 1 := by omega
  rcases he with h | h | h
  · simp only [roundTime, h, dist_self]
    positivity
  · simpa only [roundTime, h] using hb (index n t) (index_le n m ht)
  · simpa only [roundTime, h, dist_comm] using hb (index n u) (index_le n m hu)

/-- The dyadic construction produces a continuous path from local geometric
adjacent-grid control. This theorem does not assume continuity of the original path. -/
theorem continuous_limitPath (f : ℝ≥0 → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : Regular f r) : Continuous (limitPath f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (t + 1)
  have ht : t ≤ (m : ℝ≥0) := (le_add_of_nonneg_right (by positivity)).trans hm.le
  obtain ⟨C, hC, hb⟩ := hf m
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
    (2 * C * r / (1 - r) + C)
  have hlim : Tendsto (fun n : ℕ ↦ (2 * C * r / (1 - r) + C) * r ^ n)
      atTop (𝓝 0) := by simpa using hp
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds hε)).exists
  refine ⟨min 1 ((2 : ℝ)⁻¹ ^ n), by positivity, ?_⟩
  intro u hu
  have hu1 : dist u t < 1 := hu.trans_le (min_le_left _ _)
  have hun : dist u t < (2 : ℝ)⁻¹ ^ n := hu.trans_le (min_le_right _ _)
  have huR : (u : ℝ) < t + 1 := by
    change |(u : ℝ) - (t : ℝ)| < 1 at hu1
    have := (abs_sub_lt_iff.mp hu1).1
    linarith
  have hum : u ≤ (m : ℝ≥0) := by
    have hum' : u < t + 1 := by exact_mod_cast huR
    exact (hum'.trans hm).le
  have hut : u < t + (2 : ℝ≥0)⁻¹ ^ n := by
    change |(u : ℝ) - (t : ℝ)| < (2 : ℝ)⁻¹ ^ n at hun
    have h := (abs_sub_lt_iff.mp hun).1
    have hR : (u : ℝ) < t + (2 : ℝ)⁻¹ ^ n := by linarith
    exact_mod_cast hR
  have htu : t < u + (2 : ℝ≥0)⁻¹ ^ n := by
    change |(u : ℝ) - (t : ℝ)| < (2 : ℝ)⁻¹ ^ n at hun
    have h := (abs_sub_lt_iff.mp hun).2
    have hR : (t : ℝ) < u + (2 : ℝ)⁻¹ ^ n := by linarith
    exact_mod_cast hR
  calc
    dist (limitPath f u) (limitPath f t) ≤
        dist (limitPath f u) (f (roundTime n u)) +
        dist (f (roundTime n u)) (f (roundTime n t)) +
        dist (f (roundTime n t)) (limitPath f t) := dist_triangle4 _ _ _ _
    _ ≤ (C * r) * r ^ n / (1 - r) + C * r ^ n +
        (C * r) * r ^ n / (1 - r) := by
      gcongr
      · rw [dist_comm]
        exact dist_rounded_limit f hr0 hr1 hf hC m hb hum n
      · exact dist_rounded_near f r C hC hr0 m n (hb n) hum ht hut htu
      · exact dist_rounded_limit f hr0 hr1 hf hC m hb ht n
    _ = (2 * C * r / (1 - r) + C) * r ^ n := by ring
    _ < ε := hn

/-- Eventual geometric control at every bounded grid suffices; finitely many
initial levels are absorbed into an explicit finite real constant. -/
theorem regular_of_eventually (f : ℝ≥0 → ℝ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ m * 2 ^ n,
      dist (f (grid n (k + 1))) (f (grid n k)) ≤ r ^ n) : Regular f r := by
  intro m
  obtain ⟨N, hN⟩ := hf m
  let S : ℝ := ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (m * 2 ^ n + 1),
    dist (f (grid n (k + 1))) (f (grid n k)) / r ^ n
  have hS : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro n hn
    apply Finset.sum_nonneg
    intro k hk
    positivity
  refine ⟨1 + S, by positivity, ?_⟩
  intro n k hk
  by_cases hn : N ≤ n
  · exact (hN n hn k hk).trans (le_mul_of_one_le_left
      (by positivity : 0 ≤ r ^ n) (by linarith))
  · have hnN : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hkN : k ∈ Finset.range (m * 2 ^ n + 1) := Finset.mem_range.mpr (by omega)
    have hle : dist (f (grid n (k + 1))) (f (grid n k)) / r ^ n ≤ S := by
      apply le_trans (Finset.single_le_sum (fun j _ ↦ by positivity) hkN)
      exact Finset.single_le_sum
        (f := fun j : ℕ ↦ ∑ i ∈ Finset.range (m * 2 ^ j + 1),
          dist (f (grid j (i + 1))) (f (grid j i)) / r ^ j)
        (fun j _ ↦ Finset.sum_nonneg (fun _ _ ↦ by positivity)) hnN
    have hle' := (div_le_iff₀ (pow_pos hr n)).mp hle
    exact hle'.trans (mul_le_mul_of_nonneg_right (by linarith : S ≤ 1 + S) (by positivity))

end PAM.DyadicPathExtension
