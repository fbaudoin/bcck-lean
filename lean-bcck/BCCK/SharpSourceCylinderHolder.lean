module
public import BCCK.SourceCylinderHolder
public import BCCK.CylinderAhlforsMeasure
public import BCCK.AhlforsLocalPacking
public import BCCK.MetricKolmogorovControlledOrders

/-! # The sharp fixed-moment continuity threshold in the exact source metric -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000

namespace BCCK.SharpSourceCylinderHolder

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SigmaFinite μ] (d c C : ℝ) (hd : 0 < d) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ x : X, ∀ r > 0, ENNReal.ofReal (c*r^d) ≤ μ (ball x r))
  (hu : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^d))
  (θt θx : ℝ) (ht : 0 < θt) (ht1 : θt ≤ 1) (hx : 0 < θx) (hx1 : θx ≤ 1)
  (a b : ℝ) (hab : a ≤ b) (o : X) (R : ℝ) (hR : 0 ≤ R) (hB : IsCompact (closedBall o R))

local notation "M" => AnisotropicCylinderMetric.Space X θt θx ht ht1 hx hx1
local notation "Cyl" => AnisotropicCylinderMetric.cylinder X θt θx ht ht1 hx hx1 a b o R
local notation "κ" => AnisotropicCylinderMetric.original X θt θx ht ht1 hx hx1
local notation "Z" => ↥Cyl
local instance cylinderMeasurable : MeasurableSpace Z := borel Z
local instance cylinderBorel : BorelSpace Z := ⟨rfl⟩

include hd hc hC hl hu hab hR hB in
/-- The dyadic nets in the actual source cylinder have the single-exponent nearby-edge bound. -/
theorem controlled_nets :
    ∃ (F : ℕ → Finset Z) (K : ℝ≥0∞), K ≠ ⊤ ∧
      (∀ n u, ∃ v ∈ F n, edist u v ≤ ↑((1/2:ℝ≥0)^n)) ∧
      ∀ n, ((MetricKolmogorovDyadic.edges F n).card : ℝ≥0∞) ≤ K*((2:ℝ≥0∞)^(1/θt+d/θx))^n := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let D := 1/θt+d/θx
  obtain ⟨ha,hb,hD,hl',hu'⟩ := CylinderAhlforsMeasure.bounds μ θt θx ht ht1 hx hx1 d c C hd hc hC hl hu
  let ν := CylinderAhlforsMeasure.ambient μ θt θx ht ht1 hx hx1
  obtain ⟨L,hL,hcover⟩ := CylinderCovering.covering_exponent μ d c C hd hc hl hu θt θx ht ht1 hx hx1
    a b hab o R hR hB
  obtain ⟨F,_,hnet,hsep,hcard⟩ := AhlforsLocalPacking.exists_separated_dyadic_nets D
    (SourceCylinderHolder.subtype_covering hcover) hL.ne hD.le
  obtain ⟨B,hB0,hBcard⟩ := AhlforsLocalPacking.dyadic_edge_card ν D _ _ ha hb hl' hu'
    ((↑) : Z → M) isometry_subtype_coe F hsep
  let K : ℝ≥0∞ := ENNReal.ofReal B*((L+1)*(2:ℝ≥0∞)^D)
  have hK : K ≠ ⊤ := by
    dsimp only [K]
    have hf : ((2:ℝ≥0∞)^D) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hD.le (by norm_num)
    finiteness
  refine ⟨F,K,hK,fun n u ↦ hnet n (mem_univ u),?_⟩
  intro n
  have hh := ENNReal.ofReal_le_ofReal (hBcard n)
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hB0.le, ENNReal.ofReal_natCast] at hh
  exact hh.trans ((mul_le_mul' le_rfl (hcard n)).trans_eq (by simp only [K,D,mul_assoc]))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (U : (ℝ × X) → Ω → ℝ)
  (hU : ∀ q ∈ Icc a b ×ˢ closedBall o R, Measurable (U q))

local notation "original" => fun q : Z ↦ κ q.val
local notation "field" => fun q : Z ↦ U ((original) q)

include hU in
omit [MeasurableSpace X] [BorelSpace X] [P.IsComplete] in
/-- One true source moment gives the original metric moment condition at that fixed order. -/
theorem fixed_moment_condition (p : ℝ) (hp : 2 ≤ p)
    (L : ℝ) (hL : 0 ≤ L)
    (hmom : ∀ s ∈ Icc a b ×ˢ closedBall o R, ∀ t ∈ Icc a b ×ˢ closedBall o R,
      Integrable (fun ω ↦ |U s ω-U t ω| ^ p) P ∧
      (∫ ω, |U s ω-U t ω| ^ p ∂P) ≤
        L * (|s.1-t.1| ^ (θt*p)+dist s.2 t.2^(θx*p))) :
    IsKolmogorovProcess field P p p (⟨L,hL⟩ : ℝ≥0) := by
  have hp0 := zero_lt_two.trans_le hp
  let M₀ : ℝ≥0 := ⟨L,hL⟩
  change IsKolmogorovProcess field P p p M₀
  refine ⟨?_,?_,hp0,hp0⟩
  · intro s t
    rw [← Prod.borelSpace.measurable_eq]
    exact (hU ((original) s) s.property).prodMk (hU ((original) t) t.property)
  · intro s t
    let s₀ := (original) s
    let t₀ := (original) t
    obtain ⟨hi,hb⟩ := hmom s₀ s.property t₀ t.property
    have hn (ω : Ω) : 0 ≤ |U s₀ ω-U t₀ ω| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    rw [edist_dist, SourceCylinderHolder.subtype_dist θt θx ht ht1 hx hx1 a b o R s t,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    simp_rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
    have hcoe : (M₀ : ℝ≥0∞) = ENNReal.ofReal L := (ENNReal.ofReal_eq_coe_nnreal hL).symm
    rw [hcoe]
    change ENNReal.ofReal (∫ ω, |U s₀ ω-U t₀ ω| ^ p ∂P) ≤
      ENNReal.ofReal L * ENNReal.ofReal ((|s₀.1-t₀.1| ^ θt+dist s₀.2 t₀.2^θx)^p)
    rw [← ENNReal.ofReal_mul hL]
    apply ENNReal.ofReal_le_ofReal
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [Real.rpow_mul (abs_nonneg _),Real.rpow_mul dist_nonneg]
    exact Real.add_rpow_le_rpow_add (Real.rpow_nonneg (abs_nonneg _) θt)
      (Real.rpow_nonneg dist_nonneg θx) (one_le_two.trans hp)

include hd hc hC hl hu hab hR hB hU in
/-- The original jointly measurable modification has each prescribed positive
Hölder order strictly below (1-(1/θ_t+d_h/θ_x)/p) at the fixed input moment (p). -/
theorem exists_modification (p : ℝ) (hp : 2 ≤ p) (hdp : 1/θt+d/θx < p)
    (L : ℝ) (hL : 0 ≤ L)
    (hmom : ∀ s ∈ Icc a b ×ˢ closedBall o R, ∀ t ∈ Icc a b ×ˢ closedBall o R,
      Integrable (fun ω ↦ |U s ω-U t ω| ^ p) P ∧
      (∫ ω, |U s ω-U t ω| ^ p ∂P) ≤
        L * (|s.1-t.1| ^ (θt*p)+dist s.2 t.2^(θx*p))) :
    ∃ Y : Z → Ω → ℝ, Measurable (Function.uncurry Y) ∧ (∀ t, Y t =ᵐ[P] field t) ∧
      (∀ ω, Continuous (fun s ↦ Y s ω)) ∧
      ∀ γ : ℝ, 0 < γ → γ < 1-(1/θt+d/θx)/p → ∀ ω,
        ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, |Y s ω-Y t ω| ≤ K*(|((original) s).1-((original) t).1| ^ θt
          + dist ((original) s).2 ((original) t).2^θx)^γ := by
  let D := 1/θt+d/θx
  have hD : 0 < D := add_pos (div_pos one_pos ht) (div_pos hd hx)
  have hp0 := zero_lt_two.trans_le hp
  obtain ⟨F,K,hK,hnet,hedges⟩ := controlled_nets μ d c C hd hc hC hl hu θt θx ht ht1 hx hx1
    a b hab o R hR hB
  obtain ⟨Y,hY,hmod,hh⟩ := MetricKolmogorovControlledNets.exists_joint_holder_all_strict
    (fixed_moment_condition θt θx ht ht1 hx hx1 a b o R U hU p hp L hL hmom)
    F hnet K hK D hD.le hdp hedges
  refine ⟨Y,hY,hmod,fun ω ↦ (hh ω).1,?_⟩
  intro γ hγ hγp ω
  have hgap : D+γ*p < p := by
    have h := (lt_div_iff₀ hp0).mp (show γ < (p-D)/p by
      rwa [sub_div, div_self hp0.ne'])
    linarith
  obtain ⟨B,hB0,hbound⟩ := (hh ω).2 γ hγ hgap
  refine ⟨B,hB0,fun s t ↦ ?_⟩
  simpa only [Real.dist_eq,SourceCylinderHolder.subtype_dist] using hbound s t

end BCCK.SharpSourceCylinderHolder
