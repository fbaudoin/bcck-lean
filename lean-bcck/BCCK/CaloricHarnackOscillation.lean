module
public import BCCK.CaloricWindowBounds

/-! # The Harnack inequality contracts the essential caloric oscillation -/

@[expose] public section
open Filter Set
noncomputable section

namespace BCCK.CaloricHarnackOscillation
open CaloricWindowBounds

variable {A : Type*}

/-- The essential Harnack comparison supplies an actual earlier point and
an almost-everywhere later bound at every permitted time. -/
theorem compare {G H : Filter A} [CountableInterFilter G] [CountableInterFilter H]
    (v : A → ℝ) (hG : Bounded G v) (hH : Bounded H v) (C : ℝ) (hC : 0 ≤ C)
    (hh : G.limsup v ≤ C * H.liminf v) :
    ∀ᶠ z in G, ∀ᶠ y in H, v z ≤ C*v y := by
  filter_upwards [bounds_ae hG] with z hzg
  filter_upwards [bounds_ae hH] with y hy
  exact hzg.2.trans (hh.trans (mul_le_mul_of_nonneg_left hy.1 hC))

theorem bounded_shift {F : Filter A} [CountableInterFilter F] {u : A → ℝ}
    (h : Bounded F u) :
    Bounded F (fun z ↦ u z - F.liminf u) ∧
      Bounded F (fun z ↦ F.limsup u - u z) := by
  have hh := bounds_ae h
  refine ⟨⟨⟨osc F u, ?_⟩,⟨0, ?_⟩⟩, ⟨⟨osc F u, ?_⟩,⟨0, ?_⟩⟩⟩
  · exact hh.mono fun _ hz ↦ sub_le_sub_right hz.2 _
  · exact hh.mono fun _ hz ↦ sub_nonneg.mpr hz.1
  · exact hh.mono fun _ hz ↦ sub_le_sub_left hz.1 _
  · exact hh.mono fun _ hz ↦ sub_nonneg.mpr hz.2

/-- Applying Harnack to the two nonnegative shifts contracts the oscillation
on any smaller cylinder inside the later comparison cylinder. -/
theorem shrink {F G H J : Filter A} [CountableInterFilter F] [CountableInterFilter G]
    [CountableInterFilter H] [NeBot G] [NeBot J]
    (hGF : G ≤ F) (hHF : H ≤ F) (hJH : J ≤ H) (u : A → ℝ) (hu : Bounded F u)
    (C : ℝ) (hC : 0 < C)
    (hlo : G.limsup (fun z ↦ u z-F.liminf u) ≤ C*H.liminf (fun z ↦ u z-F.liminf u))
    (hhi : G.limsup (fun z ↦ F.limsup u-u z) ≤ C*H.liminf (fun z ↦ F.limsup u-u z)) :
    osc J u ≤ (1-C⁻¹)*osc F u := by
  obtain ⟨hm,hM⟩ := bounded_shift hu
  have h₁ := compare _ (bounded_mono hGF hm) (bounded_mono hHF hm) C hC.le hlo
  have h₂ := compare _ (bounded_mono hGF hM) (bounded_mono hHF hM) C hC.le hhi
  obtain ⟨z,hz₁,hz₂⟩ := (h₁.and h₂).exists
  have hs : ∀ᶠ y in J, F.liminf u+(u z-F.liminf u)/C ≤ u y ∧
      u y ≤ F.limsup u-(F.limsup u-u z)/C := by
    refine (show ∀ᶠ y in H, _ from ?_).filter_mono hJH
    filter_upwards [hz₁,hz₂] with y hy₁ hy₂
    constructor
    · have h := (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using hy₁)
      linarith
    · have h := (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using hy₂)
      linarith
  refine (osc_le_of_interval hs).trans_eq ?_
  unfold osc
  field_simp [hC.ne']
  ring

end BCCK.CaloricHarnackOscillation
