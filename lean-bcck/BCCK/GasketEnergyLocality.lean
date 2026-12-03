module
public import BCCK.GasketHarmonicApproximation
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Strong locality of the original literal gasket energy by polarization -/

@[expose] public section
open Filter Function
open Set hiding inclusion
open scoped BigOperators ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyLocality
open GasketCompactSet GasketAddresses GasketDilationSpace GasketInfinitePaths
open GasketCellGluing GasketMeshWords GasketCellResistance GasketEnergyLimit

local notation "S" => GasketInfiniteEnergy.sample
local notation "E" => GasketInfiniteEnergy.energy

/-- When every literal cell edge has zero cross term, adding and subtracting the second
function give the same finite energy. -/
theorem raw_eq_of_cross_zero (n : ℕ) (f g : Plane → ℝ)
    (h : ∀ w : List (Fin 3), w.length = n → ∀ j k : Fin 3,
      (f (cellMap w (vertex j)) - f (cellMap w (vertex k))) *
        (g (cellMap w (vertex j)) - g (cellMap w (vertex k))) = 0) :
    rawEnergy n (f+g) = rawEnergy n (f-g) := by
  induction n generalizing f g with
  | zero =>
    have h₀ := h [] rfl 0 1
    have h₁ := h [] rfl 0 2
    have h₂ := h [] rfl 1 2
    simp only [cellMap,id_eq] at h₀ h₁ h₂
    simp only [rawEnergy,GasketCellEnergy.boundaryEnergy,
      PAM.GasketHarmonicExtension.boundaryEnergy,Pi.add_apply,Pi.sub_apply]
    nlinarith
  | succ n ih =>
    simp only [rawEnergy]
    apply Finset.sum_congr rfl
    intro i _
    apply ih (f ∘ map i) (g ∘ map i)
    intro w hw j k
    exact h (i::w) (by simp [hw]) j k

/-- Real positions of literal mesh vertices in a fixed dilated original gasket. -/
def atVertex (m : ℤ) (w : List (Fin 3)) (j : Fin 3) : Space :=
  dilation m (inclusion (cellWord w (corner j)))

/-- An edge of a level-n mesh in copy m has Euclidean length at most 2^m 2^(-n). -/
theorem edge_le (m : ℤ) (w : List (Fin 3)) (j k : Fin 3) :
    dist (atVertex m w j) (atVertex m w k) ≤ (2:ℝ)^m * (1/2:ℝ)^w.length := by
  rw [atVertex,atVertex,dist_dilation]
  apply mul_le_mul_of_nonneg_left _ (zpow_nonneg (by norm_num) _)
  change dist (cellWord w (corner j)) (cellWord w (corner k)) ≤ _
  calc
    _ ≤ (1/2:ℝ)^w.length * dist (corner j) (corner k) :=
      GasketHarmonicApproximation.dist_word_le w (corner j) (corner k)
    _ ≤ _ := by
      conv_rhs => rw [← mul_one ((1/2:ℝ)^w.length)]
      exact mul_le_mul_of_nonneg_left (GasketBarycentric.vertex_dist j k) (pow_nonneg (by norm_num) _)

private theorem sample_values (u : Space → ℝ) (m : ℤ) (w : List (Fin 3)) (j : Fin 3) :
    S u m (cellMap w (vertex j)) = u (atVertex m w j) := by
  have hval := cellWord_val w (corner j)
  change (cellWord w (corner j)).val = cellMap w (vertex j) at hval
  rw [← hval,GasketInfiniteEnergy.sample_at]
  rfl

private theorem raw_sample_add (u v : Space → ℝ) (m : ℤ) (n : ℕ) :
    rawEnergy n (S (u+v) m) = rawEnergy n (S u m + S v m) := by
  apply GasketInfiniteEnergy.raw_congr
  intro x hx
  let y : Compact := ⟨x,hx⟩
  change S (u+v) m y.val = S u m y.val + S v m y.val
  rw [GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at]
  rfl

private theorem raw_sample_sub (u v : Space → ℝ) (m : ℤ) (n : ℕ) :
    rawEnergy n (S (u-v) m) = rawEnergy n (S u m - S v m) := by
  apply GasketInfiniteEnergy.raw_congr
  intro x hx
  let y : Compact := ⟨x,hx⟩
  change S (u-v) m y.val = S u m y.val - S v m y.val
  rw [GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at]
  rfl

/-- At a fixed expansion scale, every sufficiently fine physical mesh has zero
polarized cross-energy for a function constant near the other's compact support. -/
theorem eventually_raw_energy_eq (u v : Space → ℝ) (hv : HasCompactSupport v)
    (U : Set Space) (hU : IsOpen U) (hsub : tsupport v ⊆ U)
    (c : ℝ) (hc : ∀ x ∈ U, u x = c) (m : ℤ) :
    ∀ᶠ n : ℕ in atTop, rawEnergy n (S (u+v) m) = rawEnergy n (S (u-v) m) := by
  obtain ⟨δ,hδ,hthick⟩ := hv.exists_thickening_subset_open hU hsub
  have hlim : Tendsto (fun n : ℕ ↦ (2:ℝ)^m * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
        (by norm_num)).const_mul ((2:ℝ)^m)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  rw [raw_sample_add,raw_sample_sub]
  apply raw_eq_of_cross_zero
  intro w hw j k
  simp only [sample_values]
  let x := atVertex m w j
  let y := atVertex m w k
  have hxy : dist x y < δ := (edge_le m w j k).trans_lt (by rwa [hw])
  have h₁ (hx : v x ≠ 0) : u x = u y := by
    have hx' : x ∈ tsupport v := subset_closure hx
    have hy : y ∈ Metric.thickening δ (tsupport v) :=
      Metric.mem_thickening_iff.mpr ⟨x,hx',by rwa [dist_comm]⟩
    exact (hc x (hsub hx')).trans (hc y (hthick hy)).symm
  have h₂ (hy : v y ≠ 0) : u x = u y := by
    have hy' : y ∈ tsupport v := subset_closure hy
    have hx : x ∈ Metric.thickening δ (tsupport v) :=
      Metric.mem_thickening_iff.mpr ⟨y,hy',hxy⟩
    exact (hc x (hthick hx)).trans (hc y (hsub hy')).symm
  change (u x-u y)*(v x-v y) = 0
  by_cases hx : v x = 0
  · by_cases hy : v y = 0
    · simp [hx,hy]
    · rw [h₂ hy,sub_self,zero_mul]
  · rw [h₁ hx,sub_self,zero_mul]

/-- Equality passes from the terminal meshes to the exact limiting local energy. -/
theorem onCopy_add_eq_sub (u v : Space → ℝ) (hv : HasCompactSupport v)
    (U : Set Space) (hU : IsOpen U) (hsub : tsupport v ⊆ U)
    (c : ℝ) (hc : ∀ x ∈ U, u x = c) (m : ℤ) :
    GasketInfiniteEnergy.onCopy (u+v) m = GasketInfiniteEnergy.onCopy (u-v) m := by
  have hp := tendsto_atTop_iSup (extended_monotone (S (u+v) m))
  have hm := tendsto_atTop_iSup (extended_monotone (S (u-v) m))
  have heq : (fun n ↦ ENNReal.ofReal (GasketEnergyLimit.energy n (S (u+v) m))) =ᶠ[atTop]
      (fun n ↦ ENNReal.ofReal (GasketEnergyLimit.energy n (S (u-v) m))) := by
    filter_upwards [eventually_raw_energy_eq u v hv U hU hsub c hc m] with n hn
    simp only [GasketEnergyLimit.energy,hn]
  have hl : limitEnergy (S (u+v) m) = limitEnergy (S (u-v) m) :=
    tendsto_nhds_unique (hp.congr' heq) hm
  unfold GasketInfiniteEnergy.onCopy
  rw [hl]

/-- Strong locality of the literal global energy in its polarization identity. -/
theorem energy_add_eq_sub (u v : Space → ℝ) (hv : HasCompactSupport v)
    (U : Set Space) (hU : IsOpen U) (hsub : tsupport v ⊆ U)
    (c : ℝ) (hc : ∀ x ∈ U, u x = c) : E (u+v) = E (u-v) := by
  unfold GasketInfiniteEnergy.energy
  congr 1
  funext m
  exact onCopy_add_eq_sub u v hv U hU hsub c hc m

theorem real_polarization_zero (u v : Space → ℝ) (hv : HasCompactSupport v)
    (U : Set Space) (hU : IsOpen U) (hsub : tsupport v ⊆ U)
    (c : ℝ) (hc : ∀ x ∈ U, u x = c) :
    ((E (u+v)).toReal - (E (u-v)).toReal)/4 = 0 := by
  rw [energy_add_eq_sub u v hv U hU hsub c hc,sub_self,zero_div]

end BCCK.GasketEnergyLocality
