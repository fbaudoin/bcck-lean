module
public import BCCK.CylinderCovering
public import BCCK.MetricKolmogorovModification
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Original-sample Hölder modification on the exact source cylinder -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.SourceCylinderHolder

/-- The actual internal covering number is unchanged when the bounded set is read as a subtype. -/
theorem subtype_covering {Y : Type*} [MetricSpace Y] {A : Set Y} {C : ℝ≥0∞} {d : ℝ}
    (h : HasCoveringExponent A C d) : HasCoveringExponent (univ : Set A) C d := by
  have hi : Isometry ((↑) : A → Y) := isometry_subtype_coe
  have he : ((↑) : A → Y) '' (univ : Set A) = A := by rw [image_univ,Subtype.range_coe]
  have hdiam := hi.ediam_image (univ : Set A)
  rw [he] at hdiam
  refine ⟨hdiam ▸ h.ediam_lt_top,?_⟩
  intro ε hε
  have hC := hi.coveringNumber_image (A := (univ : Set A)) (ε := ε)
  rw [he] at hC
  rw [← hC]
  exact h.coveringNumber_le ε (hdiam.symm ▸ hε)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (dh c C : ℝ) (hdh : 0 < dh) (hc : 0 < c)
  (hlower : ∀ x : X, ∀ r : ℝ, 0 < r → ENNReal.ofReal (c*r^dh) ≤ μ (ball x r))
  (hupper : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C*r^dh))
  (θt θx : ℝ) (ht : 0 < θt) (ht1 : θt ≤ 1) (hx : 0 < θx) (hx1 : θx ≤ 1)
  (a b : ℝ) (hab : a ≤ b) (o : X) (R : ℝ) (hR : 0 ≤ R)
  (hB : IsCompact (closedBall o R))

local notation "Cyl" => AnisotropicCylinderMetric.cylinder X θt θx ht ht1 hx hx1 a b o R
local notation "Coord" => AnisotropicCylinderMetric.original X θt θx ht ht1 hx hx1
local instance cylinderMeasurable : MeasurableSpace (↥Cyl) := borel _
local instance cylinderBorel : BorelSpace (↥Cyl) := ⟨rfl⟩
local notation "original" => fun q : ↥Cyl ↦ Coord q.val

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The true powered-sum distance is retained when reading the original coordinates. -/
theorem subtype_dist (s t : ↥Cyl) :
    dist s t = |((original) s).1-((original) t).1| ^ θt
      + dist ((original) s).2 ((original) t).2^θx := by
  change dist s.val t.val = _
  simpa only [Homeomorph.symm_apply_apply] using
    AnisotropicCylinderMetric.dist_eq X θt θx ht ht1 hx hx1 ((original) s) ((original) t)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (U : (ℝ × X) → Ω → ℝ)
  (hU : ∀ q ∈ Icc a b ×ˢ closedBall o R, Measurable (U q))
  (hmom : ∀ p : ℝ, 2 ≤ p → ∃ L : ℝ, 0 ≤ L ∧
    ∀ s ∈ Icc a b ×ˢ closedBall o R, ∀ t ∈ Icc a b ×ˢ closedBall o R,
      Integrable (fun ω ↦ |U s ω-U t ω| ^ p) P ∧
      (∫ ω, |U s ω-U t ω| ^ p ∂P) ≤
        L * (|s.1-t.1| ^ (θt*p)+dist s.2 t.2^(θx*p)))
local notation "Z" => fun q : ↥Cyl ↦ U ((original) q)

include hU hmom in
omit [MeasurableSpace X] [OpensMeasurableSpace X] [P.IsComplete] in
/-- Exact source real moments give the all-order metric Kolmogorov condition on the same sample space. -/
theorem moment_condition (p : ℝ) (hp : 2 ≤ p) :
    ∃ L : ℝ≥0, IsKolmogorovProcess Z P p p L := by
  obtain ⟨L,hL,h⟩ := hmom p hp
  have hp0 := zero_lt_two.trans_le hp
  let Lnn : ℝ≥0 := ⟨L,hL⟩
  refine ⟨Lnn,⟨?_,?_,hp0,hp0⟩⟩
  · intro s t
    rw [← Prod.borelSpace.measurable_eq]
    exact (hU ((original) s) s.property).prodMk (hU ((original) t) t.property)
  · intro s t
    let s₀ := (original) s
    let t₀ := (original) t
    obtain ⟨hi,hb⟩ := h s₀ s.property t₀ t.property
    have hn (ω : Ω) : 0 ≤ |U s₀ ω-U t₀ ω| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    rw [edist_dist,subtype_dist θt θx ht ht1 hx hx1 a b o R s t,ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    simp_rw [edist_dist,Real.dist_eq,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
    have hcoe : (Lnn : ℝ≥0∞) = ENNReal.ofReal L := (ENNReal.ofReal_eq_coe_nnreal hL).symm
    rw [hcoe]
    change ENNReal.ofReal (∫ ω, |U s₀ ω-U t₀ ω| ^ p ∂P) ≤
       ENNReal.ofReal L * ENNReal.ofReal ((|s₀.1-t₀.1| ^ θt+dist s₀.2 t₀.2^θx)^p)
    rw [← ENNReal.ofReal_mul hL]
    apply ENNReal.ofReal_le_ofReal
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [Real.rpow_mul (abs_nonneg _),Real.rpow_mul dist_nonneg]
    exact Real.add_rpow_le_rpow_add (Real.rpow_nonneg (abs_nonneg _) θt)
      (Real.rpow_nonneg dist_nonneg θx) (one_le_two.trans hp)

include hdh hc hlower hupper hab hR hB hU hmom in
/-- A single source cylinder has a joint modification with its actual powered-sum metric Hölder bound. -/
theorem exists_modification (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ Y : ↥Cyl → Ω → ℝ, Measurable (Function.uncurry Y) ∧ (∀ t, Y t =ᵐ[P] Z t) ∧
      ∀ ω, ∃ K : ℝ, 0 ≤ K ∧ ∀ s t,
        |Y s ω-Y t ω| ≤ K*(|((original) s).1-((original) t).1| ^ θt
          + dist ((original) s).2 ((original) t).2^θx)^γ := by
  obtain ⟨L,hL,hcyl⟩ := CylinderCovering.covering_exponent μ dh c C hdh hc hlower hupper θt θx ht ht1 hx hx1
    a b hab o R hR hB
  have hd : 0 ≤ 1/θt+dh/θx := add_nonneg (div_nonneg zero_le_one ht.le) (div_nonneg hdh.le hx.le)
  obtain ⟨Y,hY,hmod,hhold⟩ := MetricKolmogorovAllOrders.exists_joint_holder_modification_all_orders
    (moment_condition θt θx ht ht1 hx hx1 a b o R U hU hmom)
    L (1/θt+dh/θx) γ (subtype_covering hcyl) hL.ne hd hγ hγ1
  refine ⟨Y,hY,hmod,?_⟩
  intro ω
  obtain ⟨K,hK,hb⟩ := hhold ω
  refine ⟨K,hK,fun s t ↦ ?_⟩
  simpa only [Real.dist_eq,subtype_dist] using hb s t

end BCCK.SourceCylinderHolder
