module
public import BCCK.ShiftedPowerWindow
public import Mathlib.Topology.MetricSpace.Bounded

/-! # The positive-time source cylinders and cofinal strict Hölder orders -/
@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace BCCK.HolderExhaustion

/-- The original strictly positive time and original spatial coordinate. -/
abbrev Domain (X : Type*) := {t : ℝ // 0 < t} × X

/-- The paper's exhaustion scale starts at two. -/
def scale (n : ℕ) : ℝ := (n : ℝ)+2

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem one_lt_scale (n : ℕ) : 1 < scale n := by
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The literal source closed cylinder in the same positive-time space. -/
def cylinder {X : Type*} [MetricSpace X] (o : X) (n : ℕ) : Set (Domain X) :=
  {z | (scale n)⁻¹ ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ scale n ∧ dist z.2 o ≤ scale n}

/-- Strictly interior cylinders are open in the original ambient positive-time product. -/
def interior {X : Type*} [MetricSpace X] (o : X) (n : ℕ) : Set (Domain X) :=
  {z | (scale n)⁻¹ < (z.1:ℝ) ∧ (z.1:ℝ) < scale n ∧ dist z.2 o < scale n}

/-- The positive-time open cylinder uses the original topology. -/
theorem isOpen_interior {X : Type*} [MetricSpace X] (o : X) (n : ℕ) :
    IsOpen (interior o n) := by
  have ht : Continuous (fun z : Domain X ↦ (z.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (isOpen_lt continuous_const ht).inter
    ((isOpen_lt ht continuous_const).inter (isOpen_lt (continuous_snd.dist continuous_const) continuous_const))

/-- Every original positive point eventually belongs to the open cylinders. -/
theorem eventually_mem_interior {X : Type*} [MetricSpace X] (o : X) (z : Domain X) :
    ∀ᶠ n in atTop, z ∈ interior o n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max ((z.1:ℝ)⁻¹) (z.1:ℝ)) (dist z.2 o))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbig : max (max ((z.1:ℝ)⁻¹) (z.1:ℝ)) (dist z.2 o) < scale n := by
    exact hN.trans (lt_of_le_of_lt hNn (by simp [scale]))
  have ht : ((z.1:ℝ)⁻¹) < scale n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hbig
  have hinv : (scale n)⁻¹ < (z.1:ℝ) := by
    simpa only [inv_inv] using (inv_lt_inv₀ (scale_pos n) (inv_pos.mpr z.1.property)).mpr ht
  exact ⟨hinv,((le_max_right _ _).trans (le_max_left _ _)).trans_lt hbig,
    (le_max_right _ _).trans_lt hbig⟩

/-- Each interior sits inside the corresponding literal closed cylinder. -/
theorem interior_subset {X : Type*} [MetricSpace X] (o : X) (n : ℕ) :
    interior o n ⊆ cylinder o n :=
  fun _ h ↦ ⟨h.1.le,h.2.1.le,h.2.2.le⟩

/-- The original closed cylinders cover the entire original strictly positive time domain. -/
theorem cover {X : Type*} [MetricSpace X] (o : X) (z : Domain X) :
    ∃ n, z ∈ cylinder o n := by
  obtain ⟨n,hn⟩ := (eventually_mem_interior o z).exists
  exact ⟨n,interior_subset o n hn⟩

/-- The original joint strict-exponent approximation uses one scalar factor per cylinder. -/
def fraction (n : ℕ) : ℝ := 1-(scale n)⁻¹

theorem fraction_pos (n : ℕ) : 0 < fraction n := by
  unfold fraction
  exact sub_pos.mpr ((inv_lt_one₀ (scale_pos n)).mpr (one_lt_scale n))

theorem fraction_lt_one (n : ℕ) : fraction n < 1 :=
  sub_lt_self _ (inv_pos.mpr (scale_pos n))

/-- Every strict target order is eventually below the product of the two approximating orders. -/
theorem eventually_power_gt (L δ : ℝ) (hL : 0 < L) (hδ : δ < L) :
    ∀ᶠ n in atTop, δ < L*(fraction n)^2 := by
  have hgap : 0 < L-δ := sub_pos.mpr hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (2*L/(L-δ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hNn' : 2*L/(L-δ) < scale n :=
    hN.trans (lt_of_le_of_lt hNn (by simp [scale]))
  have hm : 2*L < (L-δ)*(scale n) := by
    have h := (div_lt_iff₀ hgap).mp hNn'
    linarith
  have hi : 2*L*(scale n)⁻¹ < L-δ := by
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ (scale_pos n)).mpr (by linarith only [hm])
  unfold fraction
  nlinarith only [hi,mul_nonneg hL.le (sq_nonneg ((scale n)⁻¹))]

/-- Any source finite positive-time cylinder is eventually inside the actual exhausting cylinders. -/
theorem eventually_contains {X : Type*} [MetricSpace X] (o x₀ : X)
    (a b R : ℝ) (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ z : Domain X, a ≤ (z.1:ℝ) → (z.1:ℝ) ≤ b →
      dist z.2 x₀ ≤ R → z ∈ cylinder o n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max a⁻¹ b) (R+dist x₀ o))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hb : max (max a⁻¹ b) (R+dist x₀ o) < scale n :=
    hN.trans (lt_of_le_of_lt hn' (by simp [scale]))
  have h₁ : a⁻¹ < scale n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hb
  have h₂ : b ≤ scale n :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hb.le
  have h₃ : R+dist x₀ o ≤ scale n := (le_max_right _ _).trans hb.le
  have hinv : (scale n)⁻¹ ≤ a := by
    have he := (inv_lt_inv₀ (scale_pos n) (inv_pos.mpr ha)).mpr h₁
    simpa only [inv_inv] using he.le
  intro z hza hzb hzx
  exact ⟨hinv.trans hza,hzb.trans h₂,
    (dist_triangle z.2 x₀ o).trans ((add_le_add hzx le_rfl).trans h₃)⟩

end BCCK.HolderExhaustion
