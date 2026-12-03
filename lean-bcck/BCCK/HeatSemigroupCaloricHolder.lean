module

public import BCCK.CaloricVersionRead
public import BCCK.OriginalHeatCaloric
public import BCCK.HeatBoundedApproximation

/-! # The original heat semigroup inherits the interior caloric estimate -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.HeatSemigroupCaloricHolder
open CaloricWindowBounds CaloricInteriorCover CaloricInteriorGeometry ParabolicHarnackCylinders SourceDirichletFormContract

variable {X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X]
  (μ : Measure X) [SFinite μ] [μ.IsOpenPosMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (j : V →L[ℝ] Lp ℝ 2 μ) (hReg : Regular μ j) (hMark : Markovian μ j)
  (hLoc : StronglyLocal μ j)
  (hAssoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)
  (dw : ℝ) (hw : 1 ≤ dw)

local notation "cal" => OriginalWeakCaloricFamily.family μ j hReg hMark hLoc

include k hp hu s hAssoc hw in
/-- The Hölder estimate on the actual heat action is uniform over bounded
original L² observables, with every spatial point retained. -/
theorem l2_bound (H : Parameters) (hH : WeakHarnack μ cal H dw) :
    ∃ η A : ℝ, 0 < η ∧ η < 1 ∧ 0 < A ∧
      ∀ (t : ℝ), 0 < t → ∀ (x y : X) (g : X → ℝ) (B : ℝ),
        Measurable g → (∀ z, ‖g z‖ ≤ B) → MemLp g 2 μ →
        |(∫ z, p t x z * g z ∂μ) - (∫ z, p t y z * g z ∂μ)| ≤
          A*(dist x y)^η/t^(η/dw)*B := by
  obtain ⟨η,K,hη,hη₁,hK,hVer⟩ := CaloricContinuousVersion.version μ dw hw H cal hH
  let A := 2*(K+4^η)*2^(η/dw)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨η,A,hη,hη₁,hA,?_⟩
  intro t ht x y g B hg hB hgL
  have hdw : 0 < dw := zero_lt_one.trans_le hw
  have hB₀ : 0 ≤ B := (norm_nonneg (g x)).trans (hB x)
  let R := (t/2)^(1/dw)
  have hR : 0 < R := Real.rpow_pos_of_pos (half_pos ht) _
  have hRd : R^dw = t/2 := by
    dsimp [R]
    rw [← Real.rpow_mul (half_pos ht).le,div_mul_cancel₀ _ hdw.ne',Real.rpow_one]
  let e := t+(R/4)^dw/2
  let D : Cylinder X := ⟨e,x,R⟩
  let u := fun q : ℝ × X ↦ ∫ z, p q.1 q.2 z * g z ∂μ
  have hTime : Ioo (e-R^dw) e ⊆ Ioi 0 := by
    intro q hq
    change 0 < q
    have hh := hq.1
    rw [hRd] at hh
    dsimp only [e] at hh
    linarith [Real.rpow_nonneg (div_nonneg hR.le (by norm_num : (0:ℝ) ≤ 4)) dw]
  have hU (a : ℝ) (ha : 0 < a) := HeatStrongFeller.positive_time μ p hp k.nonneg k.mass a ha g hg B hB
  have hmod : |u (t,x)-u (t,y)| ≤ 2*(K+4^η)*B*(dist x y/R)^η := by
    by_cases hxy : dist x y < R/4
    · have hcal : (cal).caloric (Ioo (e-R^dw) e) (Metric.ball x R) u := by
        have hCal := OriginalHeatCaloric.source_isCaloric μ j p k s r C hu hAssoc
          (hgL.toLp g) (Ioo (e-R^dw) e) (Metric.ball x R) hTime
        have he : (fun q : ℝ × X ↦ ∫ y, p q.1 q.2 y * (hgL.toLp g) y ∂μ) = u := by
          funext q
          apply integral_congr_ae
          filter_upwards [hgL.coeFn_toLp] with z hz
          rw [hz]
        rw [he] at hCal
        exact hCal
      have hb : ∀ᶠ q in windowOf μ dw D, -B ≤ u q ∧ u q ≤ B := by
        apply eventually_window.mpr
        intro a ha
        exact ae_of_all _ fun z ↦ abs_le.mp (by simpa only [Real.norm_eq_abs] using (hU a (hTime ha)).2 z)
      have hbounded : Bounded (windowOf μ dw D) u :=
        ⟨⟨B,hb.mono fun _ h ↦ h.2⟩,⟨-B,hb.mono fun _ h ↦ h.1⟩⟩
      let : NeBot (windowOf μ dw D) := backward_neBot μ dw e x hR
      have ho : osc (windowOf μ dw D) u ≤ 2*B :=
        (osc_le_of_interval hb).trans_eq (by ring)
      obtain ⟨v,hv,heq,hest⟩ := hVer D hR u hcal hbounded
      let D' : Cylinder X := ⟨e,x,R/4⟩
      have ht' : t ∈ Ioo (D'.time-D'.radius^dw) D'.time := by
        change e-(R/4)^dw < t ∧ t < e
        have hpos := Real.rpow_pos_of_pos (div_pos hR (by norm_num : (0:ℝ) < 4)) dw
        dsimp only [e]
        constructor <;> linarith
      have hx : x ∈ Metric.ball D'.center D'.radius := Metric.mem_ball_self (by dsimp [D']; positivity)
      have hy : y ∈ Metric.ball D'.center D'.radius := by
        change dist y x < R/4
        rwa [dist_comm]
      have hread := CaloricVersionRead.eq_at μ dw D' v hv t ht' (fun z ↦ u (t,z))
        (hU t ht).1 (heq t ht')
      have h := hest ⟨(t,x),⟨ht',hx⟩⟩ ⟨(t,y),⟨ht',hy⟩⟩
      rw [hread x hx,hread y hy] at h
      have he : separation dw (t,x) (t,y) = dist x y := by
        simp [separation,Real.zero_rpow (inv_ne_zero hdw.ne')]
      change |u (t,x)-u (t,y)| ≤ K*osc (windowOf μ dw D) u*(separation dw (t,x) (t,y)/R)^η at h
      rw [he] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_nonneg dist_nonneg hR.le) _))
      nlinarith [mul_nonneg hB₀ (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) η),
        mul_le_mul_of_nonneg_left ho hK.le]
    · have hb : |u (t,x)-u (t,y)| ≤ 2*B := by
        have h₁ := (hU t ht).2 x
        have h₂ := (hU t ht).2 y
        rw [← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans (by dsimp only [u]; linarith)
      have hgeom : 1/4 ≤ dist x y/R :=
        (le_div_iff₀ hR).mpr (by linarith [le_of_not_gt hxy])
      have hpow : 1 ≤ 4^η*(dist x y/R)^η := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (div_nonneg dist_nonneg hR.le)]
        exact Real.one_le_rpow (by linarith) hη.le
      refine hb.trans ?_
      calc
        _ ≤ (2*B)*(4^η*(dist x y/R)^η) := le_mul_of_one_le_right (by positivity) hpow
        _ = (2*4^η)*B*(dist x y/R)^η := by ring
        _ ≤ 2*(K+4^η)*B*(dist x y/R)^η :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hB₀)
            (Real.rpow_nonneg (div_nonneg dist_nonneg hR.le) η)
  have hEq : 2*(K+4^η)*B*(dist x y/R)^η = A*(dist x y)^η/t^(η/dw)*B := by
    have hRη : R^η = t^(η/dw)/2^(η/dw) := by
      dsimp [R]
      rw [← Real.rpow_mul (half_pos ht).le,show 1/dw*η = η/dw by ring,
        Real.div_rpow ht.le (by norm_num : (0:ℝ) ≤ 2)]
    rw [Real.div_rpow dist_nonneg hR.le,hRη]
    dsimp [A]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  exact hmod.trans_eq hEq

include k hp hu s hAssoc hw in
/-- The same exponent and estimate hold for all original essentially
bounded observables by exhaustion in the unchanged measure. -/
theorem source_bound (H : Parameters) (hH : WeakHarnack μ cal H dw) (o : X)
    (hfin : ∀ R > 0, μ (Metric.ball o R) < ∞) :
    ∃ η A : ℝ, 0 < η ∧ η < 1 ∧ 0 < A ∧ HeatSpatialSmoothing.WeakBakryEmery μ p η dw A := by
  obtain ⟨η,A,hη,hη₁,hA,h⟩ := l2_bound μ p k hp r C hu s j hReg hMark hLoc hAssoc dw hw H hH
  refine ⟨η,A,hη,hη₁,hA,?_⟩
  intro t ht f hf x y
  let B := lpNorm f ∞ μ
  have hB : 0 ≤ B := lpNorm_nonneg
  let m := hf.aestronglyMeasurable.mk f
  let g : X → ℝ := fun z ↦ if ‖m z‖ ≤ B then m z else 0
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.ite
    (measurableSet_le (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.norm) measurable_const)
    measurable_const
  have hgb (z : X) : ‖g z‖ ≤ B := by
    by_cases hz : ‖m z‖ ≤ B
    · simpa only [g,ite_eq_left hz] using hz
    · simpa only [g,ite_eq_right hz,norm_zero] using hB
  have hEq : f =ᵐ[μ] g := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk,ae_le_lpNorm_exponent_top hf] with z hz hzb
    have hm : ‖m z‖ ≤ B := by rw [← show f z = m z from hz]; exact hzb
    simpa only [g,ite_eq_left hm] using hz
  rw [HeatSpatialSmoothing.average_congr μ p t hEq x,HeatSpatialSmoothing.average_congr μ p t hEq y]
  let gₙ := HeatBoundedApproximation.cutoff o g
  have hlim (z : X) := HeatBoundedApproximation.tendsto_average μ o g B p k hB hg hgb t ht z
  have hlim' := ((hlim x).sub (hlim y)).abs
  apply le_of_tendsto hlim'
  apply Eventually.of_forall
  intro n
  rw [neg_div,Real.rpow_neg ht.le,← div_eq_mul_inv]
  exact h t ht x y (gₙ n) B (HeatBoundedApproximation.measurable_cutoff o g hg n)
    (HeatBoundedApproximation.norm_cutoff_le o g B hB hgb n)
    (HeatBoundedApproximation.memLp_cutoff μ o g B hfin hg hgb n)

end BCCK.HeatSemigroupCaloricHolder
