module
public import Mathlib.Topology.Path
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Variation subadditivity of literal continuous path concatenation -/

@[expose] public section
open Set
open scoped ENNReal
noncomputable section
namespace BCCK.PathVariationConcat
variable {M : Type*} [MetricSpace M] {x y z : M}
local notation "I" => unitInterval
local notation "h" => (⟨(1/2:ℝ),by norm_num,by norm_num⟩ : I)
local notation "V" => fun f : I → M ↦ eVariationOn f univ

private theorem left_le (f : Path x y) (g : Path y z) :
    eVariationOn (f.trans g : I → M) (Iic h) ≤ V f := by
  let A := {u : I // u ≤ h}
  let φ : A → I := fun u ↦ ⟨2*(u.val:ℝ),by
    constructor <;> linarith [u.val.property.1,show (u.val:ℝ) ≤ 1/2 from u.property]⟩
  have hm : MonotoneOn φ univ := by
    intro u _ v _ huv
    change 2*(u.val:ℝ) ≤ 2*(v.val:ℝ)
    linarith [show (u.val:ℝ) ≤ (v.val:ℝ) from huv]
  have he : ((f.trans g : I → M) ∘ (Subtype.val : A → I)) = (f : I → M) ∘ φ := by
    funext u
    change (f.trans g) u.val = f (φ u)
    rw [Path.trans_apply,dite_eq_left (show (u.val:ℝ) ≤ 1/2 from u.property)]
  have himg : (Subtype.val : A → I) '' univ = Iic h := by
    ext u
    constructor
    · rintro ⟨v,_,rfl⟩
      exact v.property
    · intro hu
      exact ⟨⟨u,hu⟩,mem_univ _,rfl⟩
  have hr := eVariationOn.comp_eq_of_monotoneOn (f.trans g : I → M)
    (Subtype.val : A → I) (show MonotoneOn (Subtype.val : A → I) univ from fun _ _ _ _ hxy ↦ hxy)
  rw [himg] at hr
  rw [← hr,he]
  exact eVariationOn.comp_le_of_monotoneOn (f : I → M) φ hm (mapsTo_univ _ _)

private theorem right_le (f : Path x y) (g : Path y z) :
    eVariationOn (f.trans g : I → M) (Ici h) ≤ V g := by
  let A := {u : I // h ≤ u}
  let φ : A → I := fun u ↦ ⟨2*(u.val:ℝ)-1,
    by constructor <;> linarith [u.val.property.2,show (1/2:ℝ) ≤ (u.val:ℝ) from u.property]⟩
  have hm : MonotoneOn φ univ := by
    intro u _ v _ huv
    change 2*(u.val:ℝ)-1 ≤ 2*(v.val:ℝ)-1
    linarith [show (u.val:ℝ) ≤ (v.val:ℝ) from huv]
  have he : ((f.trans g : I → M) ∘ (Subtype.val : A → I)) = (g : I → M) ∘ φ := by
    funext u
    change (f.trans g) u.val = g (φ u)
    rw [Path.trans_apply]
    split_ifs with hu
    · have hu' : (u.val:ℝ) = 1/2 := le_antisymm hu u.property
      calc
        _ = y := by
          convert f.target using 1
          congr 1
          apply Subtype.ext
          change 2*(u.val:ℝ) = 1
          linarith
        _ = _ := by
          convert g.source.symm using 1
          congr 1
          apply Subtype.ext
          change 2*(u.val:ℝ)-1 = 0
          linarith
    · rfl
  have himg : (Subtype.val : A → I) '' univ = Ici h := by
    ext u
    constructor
    · rintro ⟨v,_,rfl⟩
      exact v.property
    · intro hu
      exact ⟨⟨u,hu⟩,mem_univ _,rfl⟩
  have hr := eVariationOn.comp_eq_of_monotoneOn (f.trans g : I → M)
    (Subtype.val : A → I) (show MonotoneOn (Subtype.val : A → I) univ from fun _ _ _ _ hxy ↦ hxy)
  rw [himg] at hr
  rw [← hr,he]
  exact eVariationOn.comp_le_of_monotoneOn (g : I → M) φ hm (mapsTo_univ _ _)

/-- Actual path concatenation does not increase the sum of the two genuine lengths. -/
theorem trans_le (f : Path x y) (g : Path y z) : V (f.trans g) ≤ V f + V g := by
  have he := eVariationOn.union (f.trans g : I → M)
    (s := Iic h) (t := Ici h) isGreatest_Iic isLeast_Ici
  rw [Iic_union_Ici] at he
  exact he.trans_le (add_le_add (left_le f g) (right_le f g))
end BCCK.PathVariationConcat
