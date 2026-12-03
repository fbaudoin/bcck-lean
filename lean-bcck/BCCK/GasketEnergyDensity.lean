module
public import BCCK.GasketEnergyZeroExtension
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Finite-energy uniform approximation of compactly supported functions -/

@[expose] public section
open Filter Function MeasureTheory
open Set hiding inclusion
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyDensity
open GasketCompactSet GasketAddresses GasketDilationSpace GasketInfinitePaths
open GasketCellGluing GasketEnergyZeroExtension GasketNormalizedMeasure
open GasketSpatialCovers

local notation "μ" => normalized
local notation "E" => GasketInfiniteEnergy.energy

/-- Each Euclidean compact subset of the infinite gasket is contained strictly inside the
ball of local stabilization of some dilated original gasket. -/
theorem compact_inside_copy (K : Set Space) (hK : IsCompact K) :
    ∃ n : ℕ, ∀ x ∈ K, ‖x.val‖ < (2:ℝ)^n/2 := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp
    ((hK.image (continuous_subtype_val : Continuous (fun x : Space ↦ x.val))).isBounded)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*r) (show (1:ℝ)<2 by norm_num)
  refine ⟨n,fun x hx ↦ ?_⟩
  have hx' := hr (mem_image_of_mem Subtype.val hx)
  rw [Metric.mem_closedBall,dist_zero_right] at hx'
  linarith

/-- The local stabilization ball lies in the corresponding actual copy. -/
theorem mem_range_copy (n : ℕ) (x : Space) (hx : ‖x.val‖ < (2:ℝ)^n/2) :
    x ∈ range (dilation (n:ℤ) ∘ inclusion) := by
  have hb : x.val ∈ Metric.ball (0:Plane) ((2:ℝ)^n/2) := by
    rwa [Metric.mem_ball,dist_zero_right]
  have h := (GasketProperness.carrier_inter_ball n) ▸
    (show x.val ∈ carrier ∩ Metric.ball (0:Plane) ((2:ℝ)^n/2) from ⟨x.property,hb⟩)
  obtain ⟨y,hy,he⟩ := h.1
  refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
  change (2:ℝ)^(n:ℤ) • y = x.val
  rwa [zpow_natCast]

/-- The original normalized measure has finite mass on each Euclidean compact. -/
theorem finiteOnCompacts : IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun {K} hK ↦ ?_⟩
  obtain ⟨n,hn⟩ := compact_inside_copy K hK
  have hk : K ⊆ range (dilation (n:ℤ) ∘ inclusion) := fun x hx ↦ mem_range_copy n x (hn x hx)
  have he : range (dilation (n:ℤ) ∘ inclusion) = dilation (n:ℤ) '' embeddedCompact := by
    rw [embeddedCompact, Set.range_comp]
  refine (measure_mono hk).trans_lt ?_
  rw [he,image_mass,compact_mass,mul_one]
  exact ENNReal.ofReal_lt_top

theorem dilation_inverse (n : ℤ) (x : Space) : dilation (-n) (dilation n x) = x := by
  rw [GasketInfiniteEnergy.dilation_add,add_neg_cancel]
  apply Subtype.ext
  simp [dilation]

private theorem outer_corner_lower (j : Fin 3) (hj : j ≠ 0) : 1/2 ≤ ‖vertex j‖ := by
  have h := GasketBarycentric.weight_diff 0 (vertex 0) (vertex j)
  rw [GasketBarycentric.weight_vertex,GasketBarycentric.weight_vertex,
    ite_eq_left rfl,ite_eq_right hj.symm,show vertex 0 = 0 by simp [vertex],dist_zero_left] at h
  norm_num at h
  linarith

/-- One compact copy supports simultaneous uniform approximation of a given compactly
supported continuous function at any error, by continuous finite-energy functions. -/
theorem exists_uniform_approximation (f : C(Space,ℝ)) (hf : HasCompactSupport f) :
    ∃ K : Set Space, IsCompact K ∧ tsupport f ⊆ K ∧
      ∀ ε > 0, ∃ g : C(Space,ℝ), E g < ∞ ∧ support g ⊆ K ∧
        ∀ x, |g x - f x| ≤ ε := by
  obtain ⟨n,hn⟩ := compact_inside_copy (tsupport f) hf
  let q : Compact → Space := dilation (n:ℤ) ∘ inclusion
  have hq := ((lipschitz_dilation (n:ℤ)).comp lipschitz_inclusion).continuous
  let K := range q
  have hK : IsCompact K := isCompact_range hq
  have hfK : tsupport f ⊆ K := fun x hx ↦ mem_range_copy n x (hn x hx)
  refine ⟨K,hK,hfK,fun ε hε ↦ ?_⟩
  let a : C(Compact,ℝ) := ⟨f ∘ q,f.continuous.comp hq⟩
  have ha (j : Fin 3) (hj : j ≠ 0) : a (corner j) = 0 := by
    change f (q (corner j)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hsmall := hn (q (corner j)) ht
    change ‖((2:ℝ)^(n:ℤ)) • vertex j‖ < (2:ℝ)^n/2 at hsmall
    rw [zpow_natCast,norm_smul,Real.norm_of_nonneg (pow_nonneg (by norm_num) _)] at hsmall
    have hlarge := mul_le_mul_of_nonneg_left (outer_corner_lower j hj)
      (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) n)
    linarith
  obtain ⟨u,hu,hcorner,herr⟩ := GasketHarmonicApproximation.exists_approximation a ε hε
  let v : BoundaryZero := ⟨u,⟨(hcorner 1).trans (ha 1 (by decide)),
    (hcorner 2).trans (ha 2 (by decide))⟩⟩
  let g : C(Space,ℝ) := ⟨byZero v ∘ dilation (-(n:ℤ)),
    (continuous_byZero v).comp (lipschitz_dilation (-(n:ℤ))).continuous⟩
  have hgE : E g < ∞ := by
    change E (byZero v ∘ dilation (-(n:ℤ))) < ∞
    rw [GasketInfiniteEnergy.energy_dilation,energy_byZero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu
  have hgK : support g ⊆ K := by
    intro x hx
    by_contra hnK
    apply hx
    apply byZero_outside
    intro hin
    obtain ⟨y,hy⟩ := hin
    exact hnK ⟨y, by
      change dilation (n:ℤ) (inclusion y) = x
      rw [hy]
      simpa only [neg_neg] using dilation_inverse (-(n:ℤ)) x⟩
  refine ⟨g,hgE,hgK,fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · obtain ⟨y,hy⟩ := hx
    rw [← hy]
    change |byZero v (dilation (-(n:ℤ)) (dilation (n:ℤ) (inclusion y))) - a y| ≤ ε
    rw [dilation_inverse,byZero_inclusion]
    exact herr y
  · have hz : g x = 0 := by
      by_contra hne
      exact hx (hgK hne)
    rw [hz,image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfK h))]
    simpa only [sub_self,abs_zero] using hε.le

end BCCK.GasketEnergyDensity
