module
public import BCCK.CaloricInteriorGeometry
public import Mathlib.Topology.Compactness.Lindelof

/-! # Countably many bounded-oscillation cylinders cover all close pairs -/

@[expose] public section
open Filter MeasureTheory Set
noncomputable section

namespace BCCK.CaloricInteriorCover
open CaloricWindowBounds ParabolicHarnackCylinders CaloricInteriorGeometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) (dw : ℝ) (hdw : 1 ≤ dw)

abbrev windowOf (D : Cylinder X) : Filter (ℝ × X) := backward μ dw D.time D.center D.radius

omit [MeasurableSpace X] in
theorem region_components {E D : Cylinder X} (hE : 0 < E.radius)
    (hs : region dw E ⊆ region dw D) :
    Ioo (E.time-E.radius^dw) E.time ⊆ Ioo (D.time-D.radius^dw) D.time ∧
      Metric.ball E.center E.radius ⊆ Metric.ball D.center D.radius := by
  have ht : E.time-E.radius^dw < E.time := sub_lt_self _ (Real.rpow_pos_of_pos hE _)
  obtain ⟨t,ht₁,ht₂⟩ := exists_between ht
  refine ⟨fun z hz ↦ (hs (a := (z,E.center)) ⟨hz,Metric.mem_ball_self hE⟩).1, ?_⟩
  intro x hx
  exact (hs (a := (t,x)) ⟨⟨ht₁,ht₂⟩,hx⟩).2

theorem filter_mono_of_region {E D : Cylinder X} (hE : 0 < E.radius)
    (hs : region dw E ⊆ region dw D) : windowOf μ dw E ≤ windowOf μ dw D :=
  CaloricWindowBounds.mono μ (region_components dw hE hs).1 (region_components dw hE hs).2

variable [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

include hdw in
/-- A countable cover at any separation threshold gives the source
cylinder comparison without any choice of exceptional times. -/
theorem exists_cover [SecondCountableTopology X]
    (H : Parameters) (cal : CaloricFamily X) (hH : WeakHarnack μ cal H dw) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ (D : Cylinder X), 0 < D.radius → ∀ u : ℝ × X → ℝ,
      cal.caloric (Ioo (D.time-D.radius^dw) D.time) (Metric.ball D.center D.radius) u →
      Bounded (windowOf μ dw D) u → ∀ r > 0,
      ∃ J : Set (Cylinder X), J.Countable ∧
        (∀ E ∈ J, 0 < E.radius ∧ region dw E ⊆ region dw D ∧
          osc (windowOf μ dw E) u ≤ C * osc (windowOf μ dw D) u * (r/D.radius)^η) ∧
        ∀ z w : ℝ × X, z ∈ region dw ⟨D.time,D.center,D.radius/4⟩ →
          w ∈ region dw ⟨D.time,D.center,D.radius/4⟩ → separation dw z w < r →
          ∃ E ∈ J, z ∈ region dw E ∧ w ∈ region dw E := by
  have hdw' := zero_lt_one.trans_le hdw
  obtain ⟨η,C₀,hη,hη₁,hC₀,hmod⟩ :=
    CaloricCylinderPower.power_modulus μ dw hdw' H cal hH
  let C := (C₀+1)*(4:ℝ)^η
  refine ⟨η,C,hη,hη₁,by positivity,?_⟩
  intro D hD u hcal hBound r hr
  let A := osc (windowOf μ dw D) u
  let d := D.radius/4
  have hd : 0 < d := div_pos hD (by norm_num)
  let I := region dw ⟨D.time,D.center,d⟩
  have hI : I ⊆ region dw D := region_mono dw hdw' D.time D.center hd.le (by dsimp [d]; linarith)
  let : NeBot (windowOf μ dw D) := backward_neBot μ dw D.time D.center hD
  have hA : 0 ≤ A := osc_nonneg hBound
  have hEq : C*A*(r/D.radius)^η = (C₀+1)*A*(r/d)^η := by
    have hscale : r/d = 4*(r/D.radius) := by dsimp [d]; ring
    rw [hscale, Real.mul_rpow (by norm_num) (div_nonneg hr.le hD.le)]
    dsimp only [C]
    ring
  let S : Set ((ℝ × X) × (ℝ × X)) := {q | q.1 ∈ I ∧ q.2 ∈ I ∧ separation dw q.1 q.2 < r}
  let Eset : Type _ := {E : Cylinder X // 0 < E.radius ∧ region dw E ⊆ region dw D ∧
    osc (windowOf μ dw E) u ≤ C*A*(r/D.radius)^η}
  let W : Eset → Set ((ℝ × X) × (ℝ × X)) := fun E ↦ region dw E.val ×ˢ region dw E.val
  have hcover : S ⊆ ⋃ E, W E := by
    intro q hq
    rcases le_total d r with hl | hu
    · have hp : 1 ≤ (r/d)^η := Real.one_le_rpow ((one_le_div hd).mpr hl) hη.le
      have hAC : A ≤ (C₀+1)*A*(r/d)^η := by
        have h₁ : A ≤ (C₀+1)*A := by nlinarith
        exact h₁.trans (le_mul_of_one_le_right (by positivity) hp)
      exact mem_iUnion.mpr ⟨⟨D,hD,subset_rfl,hAC.trans_eq hEq.symm⟩,hI hq.1,hI hq.2.1⟩
    · obtain ⟨t,ht,hz,hw⟩ := pair_small dw hdw D q.1 q.2 hq.1 hq.2.1 r hr hq.2.2
      let B : Cylinder X := ⟨t,q.1.2,d⟩
      let E : Cylinder X := ⟨t,q.1.2,r⟩
      have hBD : region dw B ⊆ region dw D := inside dw hdw D hD (t,q.1.2) ht
      have hEB : region dw E ⊆ region dw B := region_mono dw hdw' t q.1.2 hr.le hu
      have hparts := region_components dw hd hBD
      have hBF := filter_mono_of_region μ dw hd hBD
      have hbB : Bounded (windowOf μ dw B) u := bounded_mono hBF hBound
      let : NeBot (windowOf μ dw B) := backward_neBot μ dw t q.1.2 hd
      have hBA : osc (windowOf μ dw B) u ≤ A :=
        osc_le_of_interval ((bounds_ae hBound).filter_mono hBF)
      have hE := hmod t q.1.2 d hd u (cal.restrict hparts.1 hparts.2 hcal) hbB r hr hu
      have hfin : osc (windowOf μ dw E) u ≤ C*A*(r/D.radius)^η := by
        rw [hEq]
        refine hE.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_nonneg hr.le hd.le) _))
        exact (mul_le_mul_of_nonneg_left hBA hC₀.le).trans (by nlinarith)
      exact mem_iUnion.mpr ⟨⟨E,hr,hEB.trans hBD,hfin⟩,hz,hw⟩
  obtain ⟨J,hJ,hsub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover W
    (fun E ↦ (isOpen_region dw E.val).prod (isOpen_region dw E.val)) hcover
  refine ⟨Subtype.val '' J, hJ.image _, ?_, ?_⟩
  · rintro E ⟨A,_,rfl⟩
    exact A.property
  · intro z w hz hw hzw
    obtain ⟨E,hE,hpair⟩ := mem_iUnion₂.mp (hsub (show (z,w) ∈ S from ⟨hz,hw,hzw⟩))
    exact ⟨E.val,mem_image_of_mem _ hE,hpair.1,hpair.2⟩

end BCCK.CaloricInteriorCover
