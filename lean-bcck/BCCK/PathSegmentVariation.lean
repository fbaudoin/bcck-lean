module
public import BCCK.PathVariationConcat

/-! # Restriction of a continuous path to its actual subinterval -/

@[expose] public section
open Set
open scoped ENNReal
noncomputable section

namespace BCCK.PathSegmentVariation
variable {X : Type*} [PseudoEMetricSpace X] {x y : X}

/-- The affine monotone reparametrization of an ordered subinterval of the unit interval. -/
def reparam (s t : unitInterval) (h : s ≤ t) (u : unitInterval) : unitInterval :=
  ⟨(s:ℝ) + ((t:ℝ)-(s:ℝ))*(u:ℝ), by
    have hp : 0 ≤ (t:ℝ)-(s:ℝ) := sub_nonneg.mpr h
    constructor
    · exact add_nonneg s.property.1 (mul_nonneg hp u.property.1)
    · calc
        _ ≤ (s:ℝ)+((t:ℝ)-(s:ℝ))*1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left u.property.2 hp) _
        _ = (t:ℝ) := by ring
        _ ≤ 1 := t.property.2⟩

theorem reparam_monotone (s t : unitInterval) (h : s ≤ t) : Monotone (reparam s t h) := by
  intro u v huv
  change (s:ℝ)+((t:ℝ)-(s:ℝ))*(u:ℝ) ≤ (s:ℝ)+((t:ℝ)-(s:ℝ))*(v:ℝ)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (show (u:ℝ) ≤ (v:ℝ) from huv)
    (sub_nonneg.mpr (show (s:ℝ) ≤ (t:ℝ) from h))) _

theorem reparam_bounds (s t : unitInterval) (h : s ≤ t) (u : unitInterval) :
    reparam s t h u ∈ Icc s t := by
  change (s:ℝ) ≤ (s:ℝ)+((t:ℝ)-(s:ℝ))*(u:ℝ) ∧
    (s:ℝ)+((t:ℝ)-(s:ℝ))*(u:ℝ) ≤ (t:ℝ)
  have hp : 0 ≤ (t:ℝ)-(s:ℝ) := sub_nonneg.mpr h
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hp u.property.1)
  · calc
      _ ≤ (s:ℝ)+((t:ℝ)-(s:ℝ))*1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left u.property.2 hp) _
      _ = (t:ℝ) := by ring

/-- Actual continuous path from the value at the first time to that at the second. -/
def segment (g : Path x y) (s t : unitInterval) (h : s ≤ t) : Path (g s) (g t) where
  toFun u := g (reparam s t h u)
  continuous_toFun := g.continuous.comp ((by fun_prop : Continuous
    (fun u : unitInterval ↦ (s:ℝ)+((t:ℝ)-(s:ℝ))*(u:ℝ))).subtype_mk _)
  source' := by
    congr 1
    apply Subtype.ext
    change (s:ℝ)+((t:ℝ)-(s:ℝ))*0 = (s:ℝ)
    ring
  target' := by
    congr 1
    apply Subtype.ext
    change (s:ℝ)+((t:ℝ)-(s:ℝ))*1 = (t:ℝ)
    ring

theorem segment_variation (g : Path x y) (s t : unitInterval) (h : s ≤ t) :
    eVariationOn (segment g s t h : unitInterval → X) univ ≤
      eVariationOn (g : unitInterval → X) (Icc s t) :=
  eVariationOn.comp_le_of_monotoneOn (g : unitInterval → X) (reparam s t h)
    ((reparam_monotone s t h).monotoneOn univ) (fun u _ ↦ reparam_bounds s t h u)

theorem variation_split (g : Path x y) (t : unitInterval) :
    eVariationOn (g : unitInterval → X) univ =
      eVariationOn (g : unitInterval → X) (Icc 0 t) +
      eVariationOn (g : unitInterval → X) (Icc t 1) := by
  have he : Icc (0:unitInterval) t ∪ Icc t 1 = univ := by
    apply eq_univ_of_forall
    intro u
    rcases le_total u t with h | h
    · exact Or.inl ⟨u.property.1,h⟩
    · exact Or.inr ⟨h,u.property.2⟩
  rw [← he]
  apply eVariationOn.union
  · exact ⟨⟨t.property.1,le_rfl⟩,fun _ h ↦ h.2⟩
  · exact ⟨⟨le_rfl,t.property.2⟩,fun _ h ↦ h.1⟩

end BCCK.PathSegmentVariation
