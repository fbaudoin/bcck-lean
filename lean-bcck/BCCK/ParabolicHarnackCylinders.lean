module
public import BCCK.CaloricHarnackOscillation
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Backward cylinders and the weak parabolic Harnack comparison at power scale -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology ENNReal
noncomputable section

namespace BCCK.ParabolicHarnackCylinders
open CaloricWindowBounds

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The five scale parameters and Harnack factor, in the order of the source. -/
structure Parameters where
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
  c₅ : ℝ
  C : ℝ
  c₁_pos : 0 < c₁
  c₁_lt_c₂ : c₁ < c₂
  c₂_lt_c₃ : c₂ < c₃
  c₃_lt_c₄ : c₃ < c₄
  c₅_one : 1 < c₅
  C_pos : 0 < C

/-- The original cylinder ending at time `t` with spatial radius `R`. -/
abbrev backward (μ : Measure X) (dw t : ℝ) (x : X) (R : ℝ) : Filter (ℝ × X) :=
  window μ (Ioo (t-R^dw) t) (Metric.ball x R)

abbrev full (μ : Measure X) (H : Parameters) (dw t : ℝ) (x : X) (r : ℝ) : Filter (ℝ × X) :=
  window μ (Ioo (t-(H.c₄*r)^dw) t) (Metric.ball x (H.c₅*r))

abbrev earlier (μ : Measure X) (H : Parameters) (dw t : ℝ) (x : X) (r : ℝ) : Filter (ℝ × X) :=
  window μ (Ioo (t-(H.c₄*r)^dw+(H.c₁*r)^dw) (t-(H.c₄*r)^dw+(H.c₂*r)^dw)) (Metric.ball x r)

abbrev later (μ : Measure X) (H : Parameters) (dw t : ℝ) (x : X) (r : ℝ) : Filter (ℝ × X) :=
  window μ (Ioo (t-(H.c₄*r)^dw+(H.c₃*r)^dw) t) (Metric.ball x r)

/-- Local restriction and the two affine transformations used by the
oscillation argument. The relevant spatial open sets are metric balls. -/
structure CaloricFamily (X : Type*) [MetricSpace X] where
  caloric : Set ℝ → Set X → (ℝ × X → ℝ) → Prop
  restrict : ∀ {I J : Set ℝ} {U V : Set X} {u}, I ⊆ J → U ⊆ V →
    caloric J V u → caloric I U u
  affine : ∀ {I : Set ℝ} {x : X} {R : ℝ} {u}, 0 < R →
    caloric I (Metric.ball x R) u → ∀ a b : ℝ,
    caloric I (Metric.ball x R) (fun p ↦ a*u p+b)

/-- The actual essential inequality for bounded, nonnegative caloric
functions in translated power-scale cylinders. -/
def WeakHarnack (μ : Measure X) (cal : CaloricFamily X) (H : Parameters) (dw : ℝ) : Prop :=
  ∀ (s : ℝ) (x : X) (r : ℝ), 0 < r →
    ∀ u : ℝ × X → ℝ,
    cal.caloric (Ioo (s-(H.c₄*r)^dw) s) (Metric.ball x (H.c₅*r)) u →
    Bounded (full μ H dw s x r) u →
    (∀ᶠ z in full μ H dw s x r, 0 ≤ u z) →
    (earlier μ H dw s x r).limsup u ≤ H.C*(later μ H dw s x r).liminf u

variable (μ : Measure X) (H : Parameters) (dw : ℝ) (hdw : 0 < dw)

private theorem parameter_pos : 0 < H.c₂ ∧ 0 < H.c₃ ∧ 0 < H.c₄ ∧ 0 < H.c₅ :=
  ⟨H.c₁_pos.trans H.c₁_lt_c₂, H.c₁_pos.trans (H.c₁_lt_c₂.trans H.c₂_lt_c₃),
    H.c₁_pos.trans (H.c₁_lt_c₂.trans (H.c₂_lt_c₃.trans H.c₃_lt_c₄)),
    zero_lt_one.trans H.c₅_one⟩

include hdw in
theorem earlier_le_full (t : ℝ) (x : X) {r : ℝ} (hr : 0 < r) :
    earlier μ H dw t x r ≤ full μ H dw t x r := by
  have hh := parameter_pos H
  have hp : (H.c₂*r)^dw < (H.c₄*r)^dw :=
    Real.rpow_lt_rpow (mul_nonneg hh.1.le hr.le)
      (mul_lt_mul_of_pos_right (H.c₂_lt_c₃.trans H.c₃_lt_c₄) hr) hdw
  apply CaloricWindowBounds.mono μ
  · intro z hz
    exact ⟨by linarith [hz.1,Real.rpow_pos_of_pos (mul_pos H.c₁_pos hr) dw], by linarith [hz.2]⟩
  · exact Metric.ball_subset_ball (by nlinarith [H.c₅_one])

theorem later_le_full (t : ℝ) (x : X) {r : ℝ} (hr : 0 < r) :
    later μ H dw t x r ≤ full μ H dw t x r := by
  apply CaloricWindowBounds.mono μ
  · intro z hz
    exact ⟨by linarith [hz.1,Real.rpow_pos_of_pos (mul_pos (parameter_pos H).2.1 hr) dw], hz.2⟩
  · exact Metric.ball_subset_ball (by nlinarith [H.c₅_one])

include hdw in
theorem earlier_neBot [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]
    (t : ℝ) (x : X) {r : ℝ} (hr : 0 < r) : NeBot (earlier μ H dw t x r) := by
  apply CaloricWindowBounds.neBot μ
  · apply nonempty_Ioo.mpr
    have h := Real.rpow_lt_rpow (mul_nonneg H.c₁_pos.le hr.le)
      (mul_lt_mul_of_pos_right H.c₁_lt_c₂ hr) hdw
    linarith
  · exact (Metric.isOpen_ball.measure_pos μ ⟨x, Metric.mem_ball_self hr⟩).ne'

theorem backward_neBot [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]
    (t : ℝ) (x : X) {r : ℝ} (hr : 0 < r) : NeBot (backward μ dw t x r) := by
  apply CaloricWindowBounds.neBot μ
  · exact nonempty_Ioo.mpr (sub_lt_self _ (Real.rpow_pos_of_pos hr _))
  · exact (Metric.isOpen_ball.measure_pos μ ⟨x, Metric.mem_ball_self hr⟩).ne'

include hdw in
/-- One numerical shrinking factor embeds a smaller backward cylinder in
the later Harnack cylinder, with the full Harnack cylinder inside the original. -/
theorem exists_shrink_scale :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ R > 0,
      ∃ r : ℝ, 0 < r ∧ H.c₄*r ≤ R ∧ H.c₅*r ≤ R ∧
        δ*R ≤ r ∧ (δ*R)^dw ≤ (H.c₄*r)^dw-(H.c₃*r)^dw := by
  have hp := parameter_pos H
  let b := max 1 (max H.c₄ H.c₅)
  have hb₁ : 1 ≤ b := le_max_left _ _
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  have hb₄ : H.c₄ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb₅ : H.c₅ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  let D := H.c₄^dw-H.c₃^dw
  have hD : 0 < D := sub_pos.mpr (Real.rpow_lt_rpow hp.2.1.le H.c₃_lt_c₄ hdw)
  let v := D^(1/dw)
  have hv : 0 < v := Real.rpow_pos_of_pos hD _
  have hvD : v^dw = D := by
    dsimp only [v]
    rw [← Real.rpow_mul hD.le, div_mul_cancel₀ _ hdw.ne', Real.rpow_one]
  let δ := min 1 (min (1/b) (v/b))/2
  have hmin : 0 ≤ min 1 (min (1/b) (v/b)) :=
    (lt_min zero_lt_one (lt_min (one_div_pos.mpr hb) (div_pos hv hb))).le
  have hhalf : δ ≤ min 1 (min (1/b) (v/b)) := by dsimp only [δ]; linarith
  have hδ : 0 < δ := div_pos
    (lt_min zero_lt_one (lt_min (one_div_pos.mpr hb) (div_pos hv hb))) two_pos
  have hδl : δ < 1 := by
    dsimp only [δ]
    linarith [min_le_left (1:ℝ) (min (1/b) (v/b))]
  refine ⟨δ,hδ,hδl,?_⟩
  intro R hR
  let r := R/b
  have hr : 0 < r := div_pos hR hb
  refine ⟨r,hr,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hb₄ hr.le).trans_eq (by dsimp [r]; field_simp)
  · exact (mul_le_mul_of_nonneg_right hb₅ hr.le).trans_eq (by dsimp [r]; field_simp)
  · have h := hhalf.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_right h hR.le).trans_eq (by dsimp [r]; ring)
  · have h := hhalf.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrad : δ*R ≤ v*r := (mul_le_mul_of_nonneg_right h hR.le).trans_eq (by dsimp [r]; ring)
    refine (Real.rpow_le_rpow (mul_nonneg hδ.le hR.le) hrad hdw.le).trans_eq ?_
    rw [Real.mul_rpow hv.le hr.le, hvD, Real.mul_rpow hp.2.2.1.le hr.le,
      Real.mul_rpow hp.2.1.le hr.le]
    exact sub_mul _ _ _

include hdw in
/-- The source weak Harnack inequality gives a uniform strict contraction of
the essential oscillation of every bounded caloric function. -/
theorem oscillation [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] (cal : CaloricFamily X)
    (hH : WeakHarnack μ cal H dw) :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧ ∀ t x R, 0 < R →
      ∀ u : ℝ × X → ℝ, cal.caloric (Ioo (t-R^dw) t) (Metric.ball x R) u →
      Bounded (backward μ dw t x R) u →
      osc (backward μ dw t x (δ*R)) u ≤ θ*osc (backward μ dw t x R) u := by
  obtain ⟨δ,hδ,hδ₁,hscale⟩ := exists_shrink_scale H dw hdw
  have hCp : 0 < H.C+1 := by linarith [H.C_pos]
  let θ := 1-(H.C+1)⁻¹
  have hθ : 0 < θ := sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr (by linarith [H.C_pos])))
  have hθ₁ : θ < 1 := sub_lt_self _ (inv_pos.mpr hCp)
  refine ⟨δ,θ,hδ,hδ₁,hθ,hθ₁,?_⟩
  intro t x R hR u hu hBound
  obtain ⟨r,hr,h₄,h₅,hs,hgap⟩ := hscale R hR
  let F := backward μ dw t x R
  let G := earlier μ H dw t x r
  let L := later μ H dw t x r
  let J := backward μ dw t x (δ*R)
  let P := full μ H dw t x r
  have h₄' := Real.rpow_le_rpow (mul_nonneg (parameter_pos H).2.2.1.le hr.le) h₄ hdw.le
  have hTime : Ioo (t-(H.c₄*r)^dw) t ⊆ Ioo (t-R^dw) t := by
    intro a ha
    exact ⟨by linarith [ha.1],ha.2⟩
  have hSpace := Metric.ball_subset_ball (x := x) h₅
  have hp : P ≤ F := CaloricWindowBounds.mono μ hTime hSpace
  have hG : G ≤ P := earlier_le_full μ H dw hdw t x hr
  have hL : L ≤ P := later_le_full μ H dw t x hr
  have hJ : J ≤ L := by
    apply CaloricWindowBounds.mono μ
    · intro a ha
      exact ⟨by linarith [ha.1],ha.2⟩
    · exact Metric.ball_subset_ball hs
  let : NeBot F := backward_neBot μ dw t x hR
  let : NeBot G := earlier_neBot μ H dw hdw t x hr
  let : NeBot J := backward_neBot μ dw t x (mul_pos hδ hR)
  obtain ⟨h₁,h₂⟩ := CaloricHarnackOscillation.bounded_shift hBound
  have hu' := cal.restrict hTime hSpace hu
  have hlo := cal.affine (mul_pos (parameter_pos H).2.2.2 hr) hu' 1 (-F.liminf u)
  have hhi := cal.affine (mul_pos (parameter_pos H).2.2.2 hr) hu' (-1) (F.limsup u)
  simp only [one_mul, ← sub_eq_add_neg] at hlo
  simp only [neg_mul, one_mul, neg_add_eq_sub] at hhi
  have hnon := (bounds_ae hBound).filter_mono hp
  have hphi₁ := hH t x r hr _ hlo (bounded_mono hp h₁)
    (hnon.mono fun _ hz ↦ sub_nonneg.mpr hz.1)
  have hphi₂ := hH t x r hr _ hhi (bounded_mono hp h₂)
    (hnon.mono fun _ hz ↦ sub_nonneg.mpr hz.2)
  have hh := CaloricHarnackOscillation.shrink (hG.trans hp) (hL.trans hp) hJ u hBound H.C H.C_pos
    hphi₁ hphi₂
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg hBound)
  exact sub_le_sub_left (by
    simpa only [one_div] using one_div_le_one_div_of_le H.C_pos (by linarith : H.C ≤ H.C+1)) _

end BCCK.ParabolicHarnackCylinders
