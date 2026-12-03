module
public import BCCK.CaloricInteriorCover

/-! # The parabolic Hölder modulus on one full spatial-measure set per time -/

@[expose] public section
open Filter MeasureTheory Set
noncomputable section

namespace BCCK.CaloricInteriorHolder
open CaloricWindowBounds ParabolicHarnackCylinders CaloricInteriorGeometry CaloricInteriorCover

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] (μ : Measure X) [μ.IsOpenPosMeasure] (dw : ℝ) (hdw : 1 ≤ dw)

include hdw in
/-- One common set retains almost every state at every fixed interior time.
The same Hölder modulus holds for all pairs in that set. -/
theorem exists_good (H : Parameters) (cal : CaloricFamily X) (hH : WeakHarnack μ cal H dw) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ (D : Cylinder X), 0 < D.radius → ∀ u : ℝ × X → ℝ,
      cal.caloric (Ioo (D.time-D.radius^dw) D.time) (Metric.ball D.center D.radius) u →
      Bounded (windowOf μ dw D) u →
      ∃ G : Set (ℝ × X), G ⊆ region dw ⟨D.time,D.center,D.radius/4⟩ ∧
        (∀ t ∈ Ioo (D.time-(D.radius/4)^dw) D.time,
          ∀ᵐ x ∂μ.restrict (Metric.ball D.center (D.radius/4)), (t,x) ∈ G) ∧
        ∀ z ∈ G, ∀ w ∈ G,
          |u z-u w| ≤ C * osc (windowOf μ dw D) u * (separation dw z w/D.radius)^η := by
  obtain ⟨η,C₀,hη,hη₁,hC₀,hcover⟩ := exists_cover μ dw hdw H cal hH
  let C := C₀*(2:ℝ)^η
  refine ⟨η,C,hη,hη₁,mul_pos hC₀ (Real.rpow_pos_of_pos two_pos _),?_⟩
  intro D hD u hcal hBound
  let I := region dw ⟨D.time,D.center,D.radius/4⟩
  let A := osc (windowOf μ dw D) u
  let R := D.radius
  let : NeBot (windowOf μ dw D) := backward_neBot μ dw D.time D.center hD
  have hA : 0 ≤ A := osc_nonneg hBound
  let RatPos := {r : ℚ // 0 < (r:ℝ)}
  have hE (r : RatPos) := hcover D hD u hcal hBound (r.val:ℝ) r.property
  choose J hJ hJdata hJcover using hE
  let (r : RatPos) : Countable (J r) := (hJ r).to_subtype
  let Index := (r : RatPos) × J r
  let : Countable Index := inferInstance
  let E (i : Index) := i.2.val
  let F (i : Index) := windowOf μ dw (E i)
  let G : Set (ℝ × X) := {z | z ∈ I ∧ ∀ i : Index, z ∈ region dw (E i) →
    (F i).liminf u ≤ u z ∧ u z ≤ (F i).limsup u}
  have hdata (i : Index) := hJdata i.1 (E i) i.2.property
  have hb (i : Index) : Bounded (F i) u :=
    bounded_mono (filter_mono_of_region μ dw (hdata i).1 (hdata i).2.1) hBound
  refine ⟨G,fun _ hz ↦ hz.1,?_,?_⟩
  · intro t ht
    let U := Metric.ball D.center (D.radius/4)
    have htest : ∀ i : Index, ∀ᵐ x ∂μ, (t,x) ∈ region dw (E i) →
        (F i).liminf u ≤ u (t,x) ∧ u (t,x) ≤ (F i).limsup u := by
      intro i
      by_cases hi : t ∈ Ioo ((E i).time-(E i).radius^dw) (E i).time
      · have hm := eventually_window.mp (bounds_ae (hb i)) t hi
        have hball : MeasurableSet (Metric.ball (E i).center (E i).radius) :=
          Metric.isOpen_ball.measurableSet
        exact ((ae_restrict_iff' hball).mp hm).mono fun _ hx hxE ↦ hx hxE.2
      · exact Eventually.of_forall fun _ hx ↦ (hi hx.1).elim
    filter_upwards [(ae_all_iff.mpr htest).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := μ) (s := U) Metric.isOpen_ball.measurableSet] with x hx hxU
    exact ⟨⟨ht,hxU⟩,hx⟩
  · intro z hz w hw
    let s := separation dw z w
    rcases eq_or_lt_of_le (separation_nonneg dw z w) with hs | hs
    · have he := separation_eq_zero hs.symm
      subst w
      rw [sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg (by norm_num) _)) hA)
        (Real.rpow_nonneg (div_nonneg (separation_nonneg dw z z) hD.le) _)
    · have hs' : s < 2*s := by linarith
      obtain ⟨r,hr,hr₂⟩ := exists_rat_btwn hs'
      let q : RatPos := ⟨r,hs.trans hr⟩
      obtain ⟨D',hD',hz',hw'⟩ := hJcover q z w hz.1 hw.1 hr
      let i : Index := ⟨q,⟨D',hD'⟩⟩
      have hzB := hz.2 i hz'
      have hwB := hw.2 i hw'
      have hL : |u z-u w| ≤ osc (F i) u := abs_le.mpr
        ⟨by unfold osc; linarith [hzB.1,hwB.2],by unfold osc; linarith [hzB.2,hwB.1]⟩
      have hp : ((r:ℝ)/R)^η ≤ ((2*s)/R)^η :=
        Real.rpow_le_rpow (div_nonneg (hs.trans hr).le hD.le)
          (div_le_div_of_nonneg_right hr₂.le hD.le) hη.le
      calc
        _ ≤ osc (F i) u := hL
        _ ≤ C₀*A*((r:ℝ)/R)^η := (hdata i).2.2
        _ ≤ C₀*A*((2*s)/R)^η := mul_le_mul_of_nonneg_left hp (mul_nonneg hC₀.le hA)
        _ = _ := by
          rw [mul_div_assoc, Real.mul_rpow two_pos.le (div_nonneg hs.le hD.le)]
          dsimp only [C]
          ring

end BCCK.CaloricInteriorHolder
