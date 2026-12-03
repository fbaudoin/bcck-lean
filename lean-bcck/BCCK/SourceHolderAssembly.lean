module
public import BCCK.AhlforsSeparability
public import BCCK.SourceCylinderHolder
public import BCCK.SourceHolderPatching
public import Mathlib.Topology.MetricSpace.Holder

/-! # Global original modification from the paper's joint cylinder moment estimates -/
@[expose] public section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.SourceHolderAssembly

open HolderExhaustion

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace Ω] (μ : Measure X) {P : Measure Ω} [P.IsComplete]
  (dh c C : ℝ) (hdh : 0 < dh) (hc : 0 < c)
  (hlower : ∀ x : X, ∀ r : ℝ, 0 < r → ENNReal.ofReal (c*r^dh) ≤ μ (ball x r))
  (hupper : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C*r^dh))
  (o : X) (hB : ∀ R : ℝ, IsCompact (closedBall o R))
  (U : (ℝ × X) → Ω → ℝ) (hU : ∀ z, Measurable (U z))
  (Lt Lx : ℝ) (hLt : 0 < Lt) (hLt1 : Lt ≤ 1) (hLx : 0 < Lx) (hLx1 : Lx ≤ 1)
  (hmom : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ θt θx : ℝ,
    0 < θt → θt < Lt → 0 < θx → θx < Lx → ∀ p : ℝ, 2 ≤ p →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ × X, s.1 ∈ Icc a b → t.1 ∈ Icc a b →
      Integrable (fun ω ↦ |U s ω-U t ω| ^ p) P ∧
      (∫ ω, |U s ω-U t ω| ^ p ∂P) ≤ L*(|s.1-t.1| ^ (θt*p)+dist s.2 t.2^(θx*p)))

/-- Read the literal positive time and original spatial coordinate. -/
def coord (z : Domain X) : ℝ × X := ((z.1:ℝ),z.2)

include hdh hc hlower hupper hB hU hLt hLt1 hLx hLx1 hmom in
/-- The paper's exhausting cylinders yield one modification with every strict local order. -/
theorem exists_modification :
    ∃ V : Domain X → Ω → ℝ, Measurable (Function.uncurry V) ∧ (∀ s, V s =ᵐ[P] U (coord s)) ∧
      ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ, 0 < δt → δt < Lt → 0 < δx → δx < Lx →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : Domain X, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
            dist s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)| ^ δt + dist s.2 t.2^δx) := by
  have : SecondCountableTopology X := AhlforsSeparability.secondCountable_of_ahlfors (μ := μ) o dh c C hc hlower hupper
  apply SourceHolderPatching.exists_modification (fun z ↦ U (coord z)) o Lt Lx hLt hLx
  intro n
  let γ := fraction n
  let θt := Lt*γ
  let θx := Lx*γ
  have hg : 0 < γ := fraction_pos n
  have hg1 : γ < 1 := fraction_lt_one n
  have ht : 0 < θt := mul_pos hLt hg
  have hx : 0 < θx := mul_pos hLx hg
  have htL : θt < Lt := mul_lt_of_lt_one_right hLt hg1
  have hxL : θx < Lx := mul_lt_of_lt_one_right hLx hg1
  have ht1 : θt ≤ 1 := htL.le.trans hLt1
  have hx1 : θx ≤ 1 := hxL.le.trans hLx1
  let a := (scale n)⁻¹
  let b := scale n
  have ha : 0 < a := inv_pos.mpr (scale_pos n)
  have hab : a ≤ b := ((inv_lt_one₀ (scale_pos n)).mpr (one_lt_scale n)).le.trans (one_lt_scale n).le
  have hCyl : ∀ p : ℝ, 2 ≤ p → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Icc a b ×ˢ closedBall o b, ∀ t ∈ Icc a b ×ˢ closedBall o b,
        Integrable (fun ω ↦ |U s ω-U t ω| ^ p) P ∧
        (∫ ω, |U s ω-U t ω| ^ p ∂P) ≤ L*(|s.1-t.1| ^ (θt*p)+dist s.2 t.2^(θx*p)) := by
    intro p hp
    obtain ⟨L,hL,hm⟩ := hmom a b ha hab θt θx ht htL hx hxL p hp
    exact ⟨L,hL,fun s hs t ht ↦ hm s t hs.1 ht.1⟩
  obtain ⟨Y,hYm,hYmod,hYb⟩ := SourceCylinderHolder.exists_modification μ dh c C hdh hc hlower hupper
    θt θx ht ht1 hx hx1 a b hab o b (scale_pos n).le (hB b) U (fun z _ ↦ hU z) hCyl γ hg hg1
  let e := AnisotropicCylinderMetric.original X θt θx ht ht1 hx hx1
  let Cy := AnisotropicCylinderMetric.cylinder X θt θx ht ht1 hx hx1 a b o b
  let : MeasurableSpace Cy := borel Cy
  have : BorelSpace Cy := ⟨rfl⟩
  let toCyl : cylinder o n → Cy := fun z ↦ ⟨e.symm (coord z.val), by
    change e (e.symm (coord z.val)) ∈ Icc a b ×ˢ closedBall o b
    rw [e.apply_symm_apply]
    exact ⟨⟨z.property.1,z.property.2.1⟩,z.property.2.2⟩⟩
  have hcoord : Continuous (coord : Domain X → ℝ × X) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have htoCyl : Continuous toCyl :=
    (e.symm.continuous.comp (hcoord.comp continuous_subtype_val)).subtype_mk _
  have hmap : Measurable (fun q : (cylinder o n) × Ω ↦ (toCyl q.1,q.2)) :=
    (htoCyl.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨fun z ↦ Y (toCyl z),hYm.comp hmap,?_,?_,?_⟩
  · intro ω
    have hH : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : Cy, dist (Y s ω) (Y t ω) ≤ K*dist s t^γ := by
      obtain ⟨K,hK,hb⟩ := hYb ω
      exact ⟨K,hK,fun s t ↦ by
        rw [Real.dist_eq,SourceCylinderHolder.subtype_dist θt θx ht ht1 hx hx1 a b o b s t]
        exact hb s t⟩
    obtain ⟨K,hK,hH⟩ := hH
    let Knn : ℝ≥0 := ⟨K,hK⟩
    let γnn : ℝ≥0 := ⟨γ,hg.le⟩
    have hh : HolderWith Knn γnn (fun s : Cy ↦ Y s ω) := by
      intro s t
      change edist (Y s ω) (Y t ω) ≤ (Knn : ℝ≥0∞)*edist s t^γ
      have hcoe : (Knn : ℝ≥0∞) = ENNReal.ofReal K := (ENNReal.ofReal_eq_coe_nnreal hK).symm
      rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg hg.le,
        hcoe,← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hH s t)
    exact (hh.continuous (NNReal.coe_pos.mp hg : 0 < γnn)).comp htoCyl
  · intro z
    have h := hYmod (toCyl z)
    change Y (toCyl z) =ᵐ[P] U (e (e.symm (coord z.val))) at h
    simpa only [e.apply_symm_apply] using h
  · intro ω
    obtain ⟨K,hK,hb⟩ := hYb ω
    refine ⟨K,hK,fun s t ↦ ?_⟩
    have hs := hb (toCyl s) (toCyl t)
    change |Y (toCyl s) ω-Y (toCyl t) ω| ≤
      K * (|(e (e.symm (coord s.val))).1-(e (e.symm (coord t.val))).1| ^ θt
        + dist (e (e.symm (coord s.val))).2 (e (e.symm (coord t.val))).2^θx)^γ at hs
    rw [e.apply_symm_apply,e.apply_symm_apply] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hsplit := SourceHolderPatching.split_powers _ _ θt θx γ (abs_nonneg ((s.val.1:ℝ)-(t.val.1:ℝ)))
      (dist_nonneg (x := s.val.2) (y := t.val.2)) hg.le hg1.le
    have hte : θt*γ = Lt*(fraction n)^2 := by dsimp [θt,γ]; ring
    have hxe : θx*γ = Lx*(fraction n)^2 := by dsimp [θx,γ]; ring
    simpa only [coord,hte,hxe] using hsplit

end BCCK.SourceHolderAssembly
