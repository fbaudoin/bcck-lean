module

public import BCCK.CaloricLocalEssentialCover
public import BCCK.CaloricOscillationIteration
public import BCCK.HarnackAbsorption

/-! # Bounding the earlier Harnack cylinder by its slice integrals -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.CaloricAverageAbsorption
open CaloricWindowBounds ParabolicHarnackCylinders

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [HereditarilyLindelofSpace X]
  (μ : Measure X) [μ.IsOpenPosMeasure] (dw : ℝ) (hdw : 0 < dw)

include hdw in
/-- Spatial averaging and arbitrarily weak multiplicative oscillation loss
bound the earliest essential supremum by the original slice mass bound. -/
theorem bound (cal : CaloricFamily X) (δ θ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hθ : 0 < θ)
    (hStep : ∀ t x R, 0 < R → ∀ u : ℝ × X → ℝ,
      cal.caloric (Ioo (t-R^dw) t) (Metric.ball x R) u →
      Bounded (backward μ dw t x R) u →
      osc (backward μ dw t x (δ*R)) u ≤ θ*osc (backward μ dw t x R) u)
    (k : ℕ) (I : ℕ → Set ℝ) (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hNe : ∀ n, NeBot (window μ (I n) (U n)))
    (u : ℝ × X → ℝ) (hCal : ∀ n, cal.caloric (I n) (U n) u)
    (hBound : ∀ n, Bounded (window μ (I n) (U n)) u)
    (hNonneg : ∀ n, ∀ᶠ q in window μ (I n) (U n), 0 ≤ u q)
    (cap A V B : ℝ) (hA : 0 ≤ A) (hV : 0 < V) (hB : 0 < B) (hθk : θ^k < 1) (hprod : θ^k*B < 1)
    (hCap : ∀ n, (window μ (I n) (U n)).limsup u ≤ cap)
    (hSlice : ∀ n t, t ∈ I n → IntegrableOn (fun x ↦ u (t,x)) (U (n+1)) μ ∧
      (∫ x in U (n+1), u (t,x) ∂μ) ≤ A)
    (hTime : ∀ n : ℕ, I n ⊆ I (n+1))
    (hCenters : ∀ n q, q ∈ I n → ∀ x ∈ U n, ∃ (t R : ℝ), 0 < R ∧
      q ∈ Ioo (t-(δ^k*R)^dw) t ∧ Ioo (t-R^dw) t ⊆ I (n+1) ∧
      Metric.ball x R ⊆ U (n+1) ∧ μ (Metric.ball x (δ^k*R)) < ∞ ∧
      V ≤ B^n*(μ (Metric.ball x (δ^k*R))).toReal) :
    (window μ (I 0) (U 0)).limsup u ≤ (A/V)/(1-θ^k*B) := by
  let M (n : ℕ) := (window μ (I n) (U n)).limsup u
  apply HarnackAbsorption.bound M (A/V) B (θ^k) cap (div_nonneg hA hV.le) hB.le
    (pow_nonneg hθ.le _) hθk hprod hCap
  intro n
  let : NeBot (window μ (I n) (U n)) := hNe n
  apply CaloricLocalEssentialCover.limsup_le_of_local μ (I n) (U n) (hU n) u (hBound n)
  intro q hq x hx
  obtain ⟨t,R,hR,hqR,hI',hU',hfin,hmass⟩ := hCenters n q hq x hx
  let r := δ^k*R
  have hr : 0 < r := mul_pos (pow_pos hδ _) hR
  have hrR : r ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hδ.le hδ₁)
  let W := Metric.ball x r
  let E := backward μ dw t x R
  let F := backward μ dw t x r
  have hμpos : 0 < μ W := Metric.isOpen_ball.measure_pos μ ⟨x,Metric.mem_ball_self hr⟩
  have hVpos : 0 < (μ W).toReal := ENNReal.toReal_pos hμpos.ne' hfin.ne
  have hEU : E ≤ window μ (I (n+1)) (U (n+1)) := CaloricWindowBounds.mono μ hI' hU'
  have hFE : F ≤ E := CaloricCylinderPower.backward_mono μ dw hdw t x hr.le hrR
  let : NeBot E := backward_neBot μ dw t x hR
  have hbE := bounded_mono hEU (hBound (n+1))
  have hoscE : osc E u ≤ M (n+1) := by
    apply (CaloricSliceEssential.osc_le_limsup hbE ((hNonneg (n+1)).filter_mono hEU)).trans
    exact limsup_le_of_le hbE.2.isCoboundedUnder_flip
      ((bounds_ae (hBound (n+1))).filter_mono hEU |>.mono fun _ h ↦ h.2)
  have hoscF := CaloricOscillationIteration.scaled μ dw hdw cal δ θ hδ hδ₁ hθ.le hStep
    t x R hR u (cal.restrict hI' hU' (hCal (n+1))) hbE k
  have hW : W ⊆ U (n+1) := (Metric.ball_subset_ball hrR).trans hU'
  obtain ⟨hqInt,hqAvg⟩ := hSlice n q hq
  have hposQ := eventually_window.mp (hNonneg (n+1)) q (hTime n hq)
  have hAvg : (∫ y in W, u (q,y) ∂μ) ≤ A :=
    (setIntegral_mono_set hqInt hposQ (Eventually.of_forall hW)).trans hqAvg
  have hcA : A/(μ W).toReal ≤ (A/V)*B^n := by
    apply (div_le_iff₀ hVpos).mpr
    have h := mul_le_mul_of_nonneg_left hmass (div_nonneg hA hV.le)
    rwa [← mul_assoc,div_mul_cancel₀ _ hV.ne'] at h
  have hMax := CaloricSliceEssential.eventually_le_average_add_osc μ _ W u
    (bounded_mono hFE hbE) q hqR hfin hμpos (hqInt.mono_set hW) A hAvg
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_window.mp hMax q hqR] with y hy
  have hosc := hoscF.trans (mul_le_mul_of_nonneg_left hoscE (pow_nonneg hθ.le _))
  exact hy.trans (add_le_add hcA hosc)

end BCCK.CaloricAverageAbsorption
