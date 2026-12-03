module
public import BCCK.GasketCompactCellCutoff
public import BCCK.GasketEnergyDensity
public import BCCK.GasketBallVolume

/-! # Uniformly supported finite-energy cutoffs on the literal infinite gasket -/

@[expose] public section
open Set Function
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketUniformCutoff
open GasketCompactSet GasketCellGluing GasketMeshWords GasketAddresses
  GasketContinuousEnergy GasketSpatialCovers GasketExactMeshInterpolation
open GasketDilationSpace GasketInfinitePaths GasketIntrinsicMetric
open GasketEnergyZeroExtension GasketEnergyDensity

local notation "E" => GasketInfiniteEnergy.energy
local notation "L" => Metric.diam (compact : Set Plane)

/-- A fixed intrinsic radius containing the star of each physical unit cell. -/
def radius : ℝ := 32*L^2 + 1

theorem radius_pos : 0 < radius := by unfold radius; positivity

private theorem cell_word_eq (n : ℕ) (w : Words n) (z : Compact) :
    inclusion (cellWord (List.ofFn w) z) = cellMap n w z := by
  have hword : List.ofFn w = List.ofFn (fun i : Fin n ↦ extension w i) :=
    congrArg List.ofFn (funext (extension_fin w · |>.symm))
  apply Subtype.ext
  change (cellWord (List.ofFn w) z).val = word (extension w) n z.val
  rw [cellWord_val,hword,GasketMeshWords.ofFn_word]

private theorem scaled_cell_dist (n : ℕ) (v : Words n) (x y : Compact) :
    dist (dilation (n:ℤ) (cellMap n v x)) (dilation (n:ℤ) (cellMap n v y)) ≤ L := by
  have hd : dist x y ≤ L := Metric.dist_le_diam_of_mem compact.isCompact.isBounded
    x.property y.property
  rw [dist_dilation,zpow_natCast]
  calc
    _ ≤ (2:ℝ)^n * ((1/2:ℝ)^n * dist x y) :=
      mul_le_mul_of_nonneg_left (dist_cellMap_le n v x y) (by positivity)
    _ = dist x y := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := hd

private theorem scaled_cell_intrinsic (n : ℕ) (v : Words n) (x y : Compact) :
    distance (dilation (n:ℤ) (cellMap n v x)) (dilation (n:ℤ) (cellMap n v y)) ≤ 16*L^2 := by
  rw [distance_dilation,zpow_natCast]
  calc
    _ ≤ (2:ℝ)^n * ((16*L^2) * (1/2:ℝ)^n) :=
      mul_le_mul_of_nonneg_left (intrinsic_cellMap_le n v x y) (by positivity)
    _ = 16*L^2 := by
      rw [mul_left_comm,← mul_pow]
      norm_num

private theorem outer_norm (i : Fin 3) (hi : i ≠ 0) : 1/2 ≤ ‖vertex i‖ := by
  have h := GasketBarycentric.weight_diff 0 (vertex 0) (vertex i)
  rw [GasketBarycentric.weight_vertex,GasketBarycentric.weight_vertex,
    ite_eq_left rfl,ite_eq_right hi.symm,show vertex 0 = 0 by simp [vertex],dist_zero_left] at h
  norm_num at h
  linarith

/-- Every original point admits a unit-valued cutoff of uniformly bounded energy and support. -/
theorem exists_unit_cutoff (x : Space) :
    ∃ u : C(Space,ℝ), HasCompactSupport u ∧ E u ≤ ENNReal.ofReal 147 ∧
      (∀ y, u y ∈ Icc (0:ℝ) 1) ∧ u x = 1 ∧
      support u ⊆ GasketBallVolume.ball x radius := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(‖x.val‖+L+1)) (by norm_num : (1:ℝ) < 2)
  have hxbound : ‖x.val‖ < (2:ℝ)^n/2 := by
    linarith [Metric.diam_nonneg (s := (compact : Set Plane))]
  obtain ⟨y,hy⟩ := mem_range_copy n x hxbound
  obtain ⟨v,z,hz⟩ := GasketLocalResistance.compact_cover n y
  have hx : dilation (n:ℤ) (cellMap n v z) = x := by
    rw [hz]
    exact hy
  obtain ⟨u,hcorner,hE,hrange,hone,hactive⟩ := GasketCompactCellCutoff.exists_cutoff n v
  have hzero (i : Fin 3) (hi : i ≠ 0) : u (corner i) = 0 := by
    rw [hcorner]
    by_contra hne
    have he : ∃ k : Fin 3, word (extension v) n (vertex k) = vertex i := by
      by_contra hz
      exact hne (ite_eq_right hz)
    obtain ⟨k,hk⟩ := he
    have hk' : cellMap n v (corner k) = inclusion (corner i) := Subtype.ext hk
    have hd := scaled_cell_dist n v (corner k) z
    rw [hk',hx] at hd
    have hn' : ‖(dilation (n:ℤ) (inclusion (corner i))).val‖ ≤ L + ‖x.val‖ := by
      have htri := dist_triangle (dilation (n:ℤ) (inclusion (corner i))).val x.val (0:Plane)
      rw [dist_zero_right,dist_zero_right] at htri
      exact htri.trans (add_le_add hd le_rfl)
    change ‖((2:ℝ)^(n:ℤ)) • vertex i‖ ≤ _ at hn'
    rw [zpow_natCast,norm_smul,Real.norm_of_nonneg (by positivity)] at hn'
    have hlarge := mul_le_mul_of_nonneg_left (outer_norm i hi)
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)
    linarith
  let a : BoundaryZero := ⟨u,hzero 1 (by decide),hzero 2 (by decide)⟩
  let g : C(Space,ℝ) := ⟨byZero a ∘ dilation (-(n:ℤ)),
    (continuous_byZero a).comp (lipschitz_dilation (-(n:ℤ))).continuous⟩
  have hgE : E g ≤ ENNReal.ofReal 147 := by
    change E (byZero a ∘ dilation (-(n:ℤ))) ≤ _
    rw [GasketInfiniteEnergy.energy_dilation,energy_byZero]
    calc
      _ ≤ ENNReal.ofReal ((5/3:ℝ)^(-(n:ℤ))) * ENNReal.ofReal ((5/3:ℝ)^n * 147) :=
        mul_le_mul' le_rfl hE
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (5/3:ℝ)^(-(n:ℤ))),
          zpow_neg,zpow_natCast,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  let K := range (dilation (n:ℤ) ∘ inclusion)
  have hK : IsCompact K := isCompact_range
    (((lipschitz_dilation (n:ℤ)).comp lipschitz_inclusion).continuous)
  have hout (w : Space) (hw : w ∉ K) : g w = 0 := by
    change byZero a (dilation (-(n:ℤ)) w) = 0
    apply byZero_outside
    rintro ⟨b,hb⟩
    apply hw
    refine ⟨b,?_⟩
    change dilation (n:ℤ) (inclusion b) = w
    rw [hb]
    simpa only [neg_neg] using dilation_inverse (-(n:ℤ)) w
  have hgK : support g ⊆ K := by
    intro w hw
    by_contra h
    exact hw (hout w h)
  have hcopy (b : Compact) : g (dilation (n:ℤ) (inclusion b)) = u b := by
    change byZero a (dilation (-(n:ℤ)) (dilation (n:ℤ) (inclusion b))) = u b
    rw [dilation_inverse,byZero_inclusion]
  refine ⟨g,HasCompactSupport.of_support_subset_isCompact hK hgK,hgE,?_,?_,?_⟩
  · intro w
    by_cases hw : w ∈ K
    · obtain ⟨b,rfl⟩ := hw
      change g (dilation (n:ℤ) (inclusion b)) ∈ Icc (0:ℝ) 1
      rw [hcopy]
      obtain ⟨a',b',hh⟩ := GasketLocalResistance.compact_cover n b
      rw [← cell_word_eq] at hh
      rw [GasketEnergyZeroExtension.inclusion_injective hh.symm]
      exact hrange a' b'
    · rw [hout w hw]
      exact ⟨le_rfl,zero_le_one⟩
  · rw [← hx,← cell_word_eq,hcopy]
    exact hone z
  · intro w hw
    obtain ⟨b,rfl⟩ := hgK hw
    change g (dilation (n:ℤ) (inclusion b)) ≠ 0 at hw
    change distance (dilation (n:ℤ) (inclusion b)) x < radius
    rw [hcopy] at hw
    obtain ⟨a',b',hh⟩ := GasketLocalResistance.compact_cover n b
    rw [← cell_word_eq] at hh
    have hb := GasketEnergyZeroExtension.inclusion_injective hh
    obtain ⟨i,k,hk⟩ := hactive a' b' (hb ▸ hw)
    rw [← hh,cell_word_eq,← hx]
    have h1 := scaled_cell_intrinsic n a' b' (corner i)
    have h2 := scaled_cell_intrinsic n v (corner k) z
    rw [hk] at h2
    have htri := distance_triangle (dilation (n:ℤ) (cellMap n a' b'))
      (dilation (n:ℤ) (cellMap n a' (corner i))) (dilation (n:ℤ) (cellMap n v z))
    unfold radius
    linarith

end BCCK.GasketUniformCutoff
