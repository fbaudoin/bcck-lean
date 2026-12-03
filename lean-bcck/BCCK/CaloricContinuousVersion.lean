module
public import BCCK.CaloricInteriorHolder
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # The jointly continuous caloric representative and its actual Hölder bound -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace BCCK.CaloricContinuousVersion
open CaloricWindowBounds ParabolicHarnackCylinders CaloricInteriorGeometry CaloricInteriorCover

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) [μ.IsOpenPosMeasure] (dw : ℝ)

/-- Full measure at every fixed time makes the good set dense in its cylinder. -/
theorem dense_good (D : Cylinder X) (G : Set (ℝ × X)) (hG : G ⊆ region dw D)
    (hsection : ∀ t ∈ Ioo (D.time-D.radius^dw) D.time,
      ∀ᵐ x ∂μ.restrict (Metric.ball D.center D.radius), (t,x) ∈ G) :
    Dense (Subtype.val ⁻¹' G : Set (region dw D)) := by
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let U := Metric.ball D.center D.radius ∩ Metric.ball z.val.2 ε
  have hu : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hzU : z.val.2 ∈ U := ⟨z.property.2,Metric.mem_ball_self hε⟩
  have hpos := hu.measure_pos μ ⟨z.val.2,hzU⟩
  let : (ae (μ.restrict U)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hpos.ne')
  have hs : ∀ᵐ x ∂μ.restrict U, (z.val.1,x) ∈ G :=
    (hsection z.val.1 z.property.1).filter_mono
      (ae_mono (Measure.restrict_mono (show U ⊆ Metric.ball D.center D.radius from inter_subset_left) le_rfl))
  obtain ⟨y,hyG,hyU⟩ := (hs.and (ae_restrict_mem (μ := μ) (s := U) hu.measurableSet)).exists
  refine ⟨⟨(z.val.1,y),hG hyG⟩,hyG,?_⟩
  change dist z.val (z.val.1,y) < ε
  rw [show z.val = (z.val.1,z.val.2) from rfl, dist_prod_same_left, dist_comm]
  exact hyU.2

variable [SecondCountableTopology X] (hdw : 1 ≤ dw)

include hdw in
/-- The cited interior estimate holds for one actual continuous version,
which agrees with the original spatial class at every fixed interior time. -/
theorem version (H : Parameters) (cal : CaloricFamily X) (hH : WeakHarnack μ cal H dw) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ (D : Cylinder X), 0 < D.radius → ∀ u : ℝ × X → ℝ,
      cal.caloric (Ioo (D.time-D.radius^dw) D.time) (Metric.ball D.center D.radius) u →
      Bounded (windowOf μ dw D) u →
      let I := region dw ⟨D.time,D.center,D.radius/4⟩
      ∃ v : I → ℝ, Continuous v ∧
        (∀ t ∈ Ioo (D.time-(D.radius/4)^dw) D.time,
          ∀ᵐ x ∂μ.restrict (Metric.ball D.center (D.radius/4)),
            ∃ hx : (t,x) ∈ I, v ⟨(t,x),hx⟩ = u (t,x)) ∧
        ∀ z w : I, |v z-v w| ≤
          C * osc (windowOf μ dw D) u * (separation dw z.val w.val/D.radius)^η := by
  obtain ⟨η,C,hη,hη₁,hC,hgood⟩ := CaloricInteriorHolder.exists_good μ dw hdw H cal hH
  refine ⟨η,C,hη,hη₁,hC,?_⟩
  intro D hD u hcal hB
  obtain ⟨G,hG,hsection,hHolder⟩ := hgood D hD u hcal hB
  let I := region dw ⟨D.time,D.center,D.radius/4⟩
  let V : Set I := Subtype.val ⁻¹' G
  let f : V → ℝ := fun z ↦ u z.val.val
  let A := osc (windowOf μ dw D) u
  let : NeBot (windowOf μ dw D) := backward_neBot μ dw D.time D.center hD
  have hA : 0 ≤ A := osc_nonneg hB
  have hV : Dense V := dense_good μ dw ⟨D.time,D.center,D.radius/4⟩ G hG hsection
  have hwp : 0 < 1/dw := one_div_pos.mpr (zero_lt_one.trans_le hdw)
  let φ (s : ℝ) := C*A*((s^(1/dw)+s)/D.radius)^η
  have hφ : Continuous φ := continuous_const.mul
    ((Real.continuous_rpow_const hη.le).comp
      (((Real.continuous_rpow_const hwp.le).add continuous_id).div_const _))
  have hφ₀ : φ 0 = 0 := by
    dsimp only [φ]
    rw [Real.zero_rpow hwp.ne',add_zero,zero_div,Real.zero_rpow hη.ne',mul_zero]
  have hf : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    have hc₀ : ContinuousAt φ (0:ℝ) := hφ.continuousAt
    obtain ⟨δ,hδ,hφδ⟩ := Metric.continuousAt_iff.mp hc₀ ε hε
    refine ⟨δ,hδ,?_⟩
    intro z w hzw
    let a := z.val.val
    let b := w.val.val
    let r := dist a b
    have hr : 0 ≤ r := dist_nonneg
    have ht : |a.1-b.1| ≤ r := by
      dsimp only [r]
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have hx : dist a.2 b.2 ≤ r := by dsimp only [r]; rw [Prod.dist_eq]; exact le_max_right _ _
    have hdist : separation dw a b ≤ r^(1/dw)+r :=
      add_le_add (Real.rpow_le_rpow (abs_nonneg _) ht hwp.le) hx
    have hs : 0 ≤ separation dw a b := separation_nonneg dw a b
    have he : |f z-f w| ≤ φ r := (hHolder a z.property b w.property).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hs hD.le)
        (div_le_div_of_nonneg_right hdist hD.le) hη.le) (mul_nonneg hC.le hA))
    have hn : dist r (0:ℝ) < δ := by rw [Real.dist_eq,sub_zero,abs_of_nonneg hr]; exact hzw
    have hlt := hφδ hn
    rw [hφ₀,Real.dist_eq,sub_zero] at hlt
    exact he.trans_lt ((le_abs_self _).trans_lt hlt)
  let v := hV.extend f
  have hv : Continuous v := (hV.uniformContinuous_extend hf).continuous
  have heq (z : I) (hz : z ∈ V) : v z = u z.val := hV.extend_of_ind hf ⟨z,hz⟩
  refine ⟨v,hv,?_,?_⟩
  · intro t ht
    filter_upwards [hsection t ht] with x hx
    exact ⟨hG hx, heq ⟨(t,x),hG hx⟩ hx⟩
  · let S : Set (I × I) := {q | |v q.1-v q.2| ≤
      C*A*(separation dw q.1.val q.2.val / D.radius)^η}
    have htime : Continuous (fun q : I × I ↦ |q.1.val.1-q.2.val.1|^(1/dw)) :=
      (Real.continuous_rpow_const hwp.le).comp (by fun_prop)
    have hspace : Continuous (fun q : I × I ↦ dist q.1.val.2 q.2.val.2) := by fun_prop
    have hrhs : Continuous (fun q : I × I ↦
        C*A*(separation dw q.1.val q.2.val / D.radius)^η) :=
      continuous_const.mul ((Real.continuous_rpow_const hη.le).comp
        ((htime.add hspace).div_const _))
    have hclosed : IsClosed S := isClosed_le (by fun_prop) hrhs
    have hsub : V ×ˢ V ⊆ S := by
      intro q hq
      change |v q.1-v q.2| ≤ C*A*(separation dw q.1.val q.2.val / D.radius)^η
      rw [heq q.1 hq.1, heq q.2 hq.2]
      exact hHolder _ hq.1 _ hq.2
    intro z w
    exact closure_minimal hsub hclosed ((hV.prod hV) (z,w))

end BCCK.CaloricContinuousVersion
