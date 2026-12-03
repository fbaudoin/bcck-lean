module
public import BCCK.GasketDyadicCellPartition
public import BCCK.GasketInfiniteEnergyQuadratic
public import BCCK.GasketEnergyZeroExtension

/-! # The harmonic distance profile is constant outside its truncation region -/

@[expose] public section
open Set hiding inclusion
open Function
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketTruncatedWeightEnergy
open GasketDilationSpace GasketIntrinsicMetric GasketInfinitePaths
open GasketAddresses GasketCompactSet GasketCellGluing GasketSpatialCovers
open GasketGlobalHarmonicWeight GasketHarmonicWeightBounds GasketHarmonicMeshWeight
open GasketEnergyDensity GasketPathDilation GasketEnergyZeroExtension GasketContinuousEnergy
open GasketInfiniteEnergyQuadratic GasketPhysicalCellEnergy GasketEnergyLimit GasketDyadicCellPartition

local notation "E" => GasketInfiniteEnergy.energy
local notation "D" => diameterBound

theorem weight_constant_far (x y : Space) (L : ℝ) (h : L+D ≤ distance x y) :
    weight x L y = L := by
  obtain ⟨n,v,z,rfl⟩ := unitCell_cover y
  have ha (i : Fin 3) : cellData x L n v (vertex i) = L := by
    rw [show vertex i = (corner i).val from rfl,cellData_at,clippedDistance]
    apply min_eq_left
    have hp := unitCell_distance n v (corner i) z
    have ht := distance_triangle x (unitCell n v (corner i)) (unitCell n v z)
    linarith
  rw [weight_unitCell]
  have hh := harmonic_range (cellData x L n v) z
  change min _ (min _ _) ≤ _ ∧ _ ≤ max _ (max _ _) at hh
  simp only [ha, min_self, max_self] at hh
  exact le_antisymm hh.2 hh.1

private theorem exterior_distance (x y : Space) (L : ℝ)
    (hy : ‖x.val‖ + (L+D) ≤ ‖y.val‖) : L+D ≤ distance x y := by
  have h := norm_le_norm_add_norm_sub' y.val x.val
  have h' := euclidean_le x y
  change dist x.val y.val ≤ _ at h'
  rw [dist_comm,dist_eq_norm] at h'
  linarith

private theorem outer_norm (i : Fin 3) (hi : i ≠ 0) : 1/2 ≤ ‖vertex i‖ := by
  have h := GasketBarycentric.weight_diff 0 (vertex 0) (vertex i)
  rw [GasketBarycentric.weight_vertex,GasketBarycentric.weight_vertex,
    ite_eq_left rfl,ite_eq_right hi.symm,show vertex 0 = 0 by simp [vertex],dist_zero_left] at h
  norm_num at h
  linarith

private theorem compact_energy_sub_const (f : C(Compact,ℝ)) (c : ℝ)
    (hf : formEnergy f < ∞) : formEnergy (f-ContinuousMap.const Compact c) < ∞ := by
  let F := GasketContinuousEnergy.planeVersion f
  have h : formEnergy (f-ContinuousMap.const Compact c) =
      limitEnergy (F-(fun _ ↦ c)) := by
    unfold formEnergy
    apply GasketInfiniteEnergy.limit_congr
    intro y hy
    let q : Compact := ⟨y,hy⟩
    rw [show y = q.val from rfl, GasketContinuousEnergy.planeVersion_at]
    change f q-c = GasketContinuousEnergy.planeVersion f q.val-c
    rw [GasketContinuousEnergy.planeVersion_at]
  rw [h]
  have hq := compact_parallelogram F (fun _ ↦ c)
  rw [limitEnergy_const,mul_zero,add_zero] at hq
  exact ((le_add_left le_rfl).trans_eq hq).trans_lt (ENNReal.mul_lt_top (by norm_num) hf)

private theorem copy_profile_energy (x : Space) (L : ℝ) (n : ℕ) :
    formEnergy (onCopy x L n) < ∞ := by
  let W : C(Space,ℝ) := ⟨weight x L,continuous_weight x L⟩
  have h : GasketInfiniteEnergy.onCopy W (n:ℤ) < ∞ := by
    rw [onCopy_eq_sum]
    exact ENNReal.sum_lt_top.mpr (fun v _ ↦
      (cellProfile_energy_le x L n v).trans_lt ENNReal.ofReal_lt_top)
  have he : formEnergy (onCopy x L n) =
      limitEnergy (GasketInfiniteEnergy.sample W (n:ℤ)) := by
    unfold formEnergy
    apply GasketInfiniteEnergy.limit_congr
    intro y hy
    let q : Compact := ⟨y,hy⟩
    rw [show y = q.val from rfl, GasketContinuousEnergy.planeVersion_at,
      GasketInfiniteEnergy.sample_at]
    exact (weight_onCopy x L n q).symm
  unfold GasketInfiniteEnergy.onCopy at h
  rw [← he] at h
  apply lt_top_iff_ne_top.mpr
  intro he
  have hp : ENNReal.ofReal ((3/5:ℝ)^(n:ℤ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [he,ENNReal.mul_top hp] at h
  exact lt_irrefl _ h

/-- Subtracting the constant tail yields a continuous, compactly supported finite-energy profile. -/
theorem shiftedWeight_finite (x : Space) (L : ℝ) :
    ∃ g : C(Space,ℝ), (∀ y, g y = weight x L y-L) ∧ HasCompactSupport g ∧ E g < ∞ := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(‖x.val‖+(L+D))) (by norm_num : (1:ℝ) < 2)
  let u : C(Compact,ℝ) := onCopy x L n - ContinuousMap.const Compact L
  have hb (i : Fin 3) (hi : i ≠ 0) : u (corner i) = 0 := by
    change onCopy x L n (corner i)-L = 0
    rw [← weight_onCopy,weight_constant_far x _ L,sub_self]
    apply exterior_distance
    have h := mul_le_mul_of_nonneg_left (outer_norm i hi) (by positivity : 0 ≤ (2:ℝ)^n)
    change ‖x.val‖+(L+D) ≤ ‖((2:ℝ)^(n:ℤ)) • vertex i‖
    rw [zpow_natCast,norm_smul,Real.norm_of_nonneg (by positivity)]
    linarith
  let a : BoundaryZero := ⟨u,hb 1 (by decide),hb 2 (by decide)⟩
  let g : C(Space,ℝ) := ⟨byZero a ∘ dilation (-(n:ℤ)),
    (continuous_byZero a).comp (continuous_dilation (-(n:ℤ)))⟩
  refine ⟨g,?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ range (dilation (n:ℤ) ∘ inclusion)
    · obtain ⟨q,rfl⟩ := hy
      change byZero a (dilation (-(n:ℤ)) (dilation (n:ℤ) (inclusion q))) =
        weight x L (dilation (n:ℤ) (inclusion q))-L
      rw [dilation_inverse,byZero_inclusion,weight_onCopy]
      rfl
    · have hlarge : (2:ℝ)^n/2 ≤ ‖y.val‖ := le_of_not_gt
        (fun h ↦ hy (mem_range_copy n y h))
      have hflat := weight_constant_far x y L (exterior_distance x y L (by linarith))
      have hout : dilation (-(n:ℤ)) y ∉ range inclusion := by
        rintro ⟨q,hq⟩
        apply hy
        refine ⟨q,?_⟩
        change dilation (n:ℤ) (inclusion q) = y
        rw [hq]
        simpa only [neg_neg] using dilation_inverse (-(n:ℤ)) y
      change byZero a (dilation (-(n:ℤ)) y) = weight x L y-L
      rw [byZero_outside a _ hout,hflat,sub_self]
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_range ((continuous_dilation (n:ℤ)).comp lipschitz_inclusion.continuous)) ?_
    intro y hy
    by_contra hn'
    apply hy
    apply byZero_outside
    rintro ⟨q,hq⟩
    apply hn'
    refine ⟨q,?_⟩
    change dilation (n:ℤ) (inclusion q) = y
    rw [hq]
    simpa only [neg_neg] using dilation_inverse (-(n:ℤ)) y
  · change E (byZero a ∘ dilation (-(n:ℤ))) < ∞
    rw [GasketInfiniteEnergy.energy_dilation,energy_byZero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (compact_energy_sub_const (onCopy x L n) L (copy_profile_energy x L n))

theorem weight_energy_finite (x : Space) (L : ℝ) : E (weight x L) < ∞ := by
  obtain ⟨v,hv,_,hE⟩ := shiftedWeight_finite x L
  have h : weight x L = (v : Space → ℝ) + fun _ ↦ L := by
    funext y
    change weight x L y = v y+L
    rw [hv]
    ring
  rw [h]
  have hh := energy_add_le (v : Space → ℝ) (fun _ ↦ L)
  rw [energy_const,mul_zero,add_zero] at hh
  exact hh.trans_lt (ENNReal.mul_lt_top (by norm_num) hE)

theorem scaledWeight_energy_finite (m : ℤ) (x : Space) (L : ℝ) :
    E (scaledWeight m x L) < ∞ := by
  change E (weight (dilation (-m) x) L ∘ dilation (-m)) < ∞
  rw [GasketInfiniteEnergy.energy_dilation]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weight_energy_finite _ _)

theorem shiftedScaledWeight_finite (m : ℤ) (x : Space) (L : ℝ) :
    ∃ g : C(Space,ℝ), (∀ y, g y = scaledWeight m x L y-L) ∧ HasCompactSupport g ∧ E g < ∞ := by
  obtain ⟨v,hv,hc,hE⟩ := shiftedWeight_finite (dilation (-m) x) L
  let g := pull (-m) v
  refine ⟨g,fun y ↦ hv (dilation (-m) y),?_,?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (hc.isCompact.image (continuous_dilation m)) ?_
    intro y hy
    refine ⟨dilation (-m) y,subset_closure hy,?_⟩
    simpa only [neg_neg] using dilation_inverse (-m) y
  · change E (v ∘ dilation (-m)) < ∞
    rw [GasketInfiniteEnergy.energy_dilation]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE

end BCCK.GasketTruncatedWeightEnergy
