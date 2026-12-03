module
public import BCCK.GasketProperness
public import BCCK.PathSegmentVariation

/-! # Actual intrinsic midpoints of the proper original gasket -/

@[expose] public section
open Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketMidpoint
open GasketDilationSpace GasketIntrinsicMetric GasketPathDilation PathSegmentVariation

private theorem distance_left_continuous (x : Space) : Continuous (distance x) := by
  obtain ⟨C,hC,h⟩ := GasketMetricComparison.comparable
  apply Metric.continuous_iff.mpr
  intro y ε hε
  refine ⟨ε/C,div_pos hε hC,?_⟩
  intro z hz
  rw [Real.dist_eq]
  have hp : |distance x z - distance x y| ≤ distance z y := by
    apply abs_le.mpr
    constructor
    · linarith [distance_triangle x z y]
    · linarith [distance_triangle x y z,distance_comm y z]
  have he : C*dist z y < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hz
  exact hp.trans_lt ((h z y).2.trans_lt he)

/-- Both actual end distances are bounded in sum by the Euclidean length of this path. -/
theorem distance_split {x y : Space} (g : Path x y) (t : unitInterval) (hg : length g ≠ ∞) :
    distance x (g t) + distance (g t) y ≤ (length g).toReal := by
  let a := (segment g 0 t t.property.1).cast g.source.symm rfl
  let b := (segment g t 1 t.property.2).cast rfl g.target.symm
  have ha : intrinsicEDist x (g t) ≤
      eVariationOn (g : unitInterval → Space) (Icc 0 t) :=
    (iInf_le (fun p : Path x (g t) ↦ length p) a).trans (segment_variation g 0 t t.property.1)
  have hb : intrinsicEDist (g t) y ≤
      eVariationOn (g : unitInterval → Space) (Icc t 1) :=
    (iInf_le (fun p : Path (g t) y ↦ length p) b).trans (segment_variation g t 1 t.property.2)
  have h := add_le_add ha hb
  rw [← variation_split] at h
  have h' := ENNReal.toReal_mono hg h
  rw [ENNReal.toReal_add (GasketInfinitePaths.intrinsic_lt_top x (g t)).ne
    (GasketInfinitePaths.intrinsic_lt_top (g t) y).ne] at h'
  exact h'

private theorem path_near (x y : Space) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Path x y, length g < ENNReal.ofReal (distance x y+ε) := by
  apply iInf_lt_iff.mp
  change intrinsicEDist x y < ENNReal.ofReal (distance x y+ε)
  have h : ENNReal.ofReal (distance x y) = intrinsicEDist x y :=
    ENNReal.ofReal_toReal (GasketInfinitePaths.intrinsic_lt_top x y).ne
  rw [← h]
  exact (ENNReal.ofReal_lt_ofReal_iff (by
    have hh : 0 ≤ distance x y := ENNReal.toReal_nonneg
    linarith)).mpr (lt_add_of_pos_right _ hε)

private theorem midpoint_near (x y : Space) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : Space, distance x z = distance x y/2 ∧ distance z y < distance x y/2+ε := by
  obtain ⟨g,hg⟩ := path_near x y ε hε
  let f := fun v : ℝ ↦ distance x (g.extend v)
  have hf : Continuous f := (distance_left_continuous x).comp g.continuous_extend
  have h0 : f 0 = 0 := by dsimp only [f]; rw [g.extend_zero,distance_self]
  have h1 : f 1 = distance x y := by dsimp only [f]; rw [g.extend_one]
  have hd : 0 ≤ distance x y := ENNReal.toReal_nonneg
  have hh : distance x y/2 ∈ Icc (f 0) (f 1) := by rw [h0,h1]; constructor <;> linarith
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    hf.continuousOn hh
  let t : unitInterval := ⟨u,hu⟩
  have he' : distance x (g t) = distance x y/2 := by
    change distance x (g.extend (t:ℝ)) = _ at he
    rwa [Path.extend_extends'] at he
  have hsum := distance_split g t (hg.trans ENNReal.ofReal_lt_top).ne
  have hreal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hg
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ distance x y+ε)] at hreal
  exact ⟨g t,he',by linarith⟩

/-- Every pair in the actual intrinsic metric has an exact metric midpoint. -/
theorem exists_midpoint (x y : Space) :
    ∃ z : Space, distance x z = distance x y/2 ∧ distance z y = distance x y/2 := by
  let A : Set Space := {z | distance x z = distance x y/2}
  let : ProperSpace Space := GasketProperness.euclidean_proper
  have hA : IsClosed A := isClosed_eq (distance_left_continuous x) continuous_const
  have hsub : A ⊆ Metric.closedBall x (distance x y/2) := by
    intro a ha
    change distance x a = _ at ha
    change dist a x ≤ _
    calc
      _ ≤ distance a x := euclidean_le a x
      _ = _ := (distance_comm a x).trans ha
  have hAc := (isCompact_closedBall x (distance x y/2)).of_isClosed_subset hA hsub
  obtain ⟨z,hz,_⟩ := midpoint_near x y 1 one_pos
  have hfun : Continuous (fun z : Space ↦ distance z y) := by
    simpa only [distance_comm _ y] using distance_left_continuous y
  obtain ⟨w,hw,hmin⟩ := hAc.exists_isMinOn ⟨z,hz⟩ hfun.continuousOn
  change distance x w = _ at hw
  refine ⟨w,hw,le_antisymm ?_ (by linarith [distance_triangle x w y])⟩
  by_contra! hlt
  obtain ⟨u,hu,hud⟩ := midpoint_near x y (distance w y-distance x y/2) (sub_pos.mpr hlt)
  have hm : distance w y ≤ distance u y := hmin hu
  linarith

end BCCK.GasketMidpoint
