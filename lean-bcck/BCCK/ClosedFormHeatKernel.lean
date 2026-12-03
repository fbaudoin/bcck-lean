module
public import BCCK.PositiveTimeHeat
public import PAM.L2Pairing
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Continuous heat rows from bounded form evaluation and positive-time smoothing -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section

namespace BCCK.ClosedFormHeatKernel

variable {X V : Type*} [MeasurableSpace X] [TopologicalSpace X]
  (μ : Measure X) [Measure.IsOpenPosMeasure μ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (j : V →L[ℝ] (Lp ℝ 2 μ)) (eval : X → V →L[ℝ] ℝ)
  (heval : Continuous eval)
  (hae : ∀ u, (j u : X → ℝ) =ᵐ[μ] fun x ↦ eval x u)
  (T : ℝ≥0 → (Lp ℝ 2 μ) →L[ℝ] (Lp ℝ 2 μ))
  (lift : ∀ t : ℝ≥0, 0 < t → (Lp ℝ 2 μ) →L[ℝ] V)
  (hlift : ∀ t ht, j.comp (lift t ht) = T t)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))

/-- The exact Riesz row of evaluation of the original semigroup on the form. -/
def row (t : ℝ≥0) (ht : 0 < t) (x : X) : (Lp ℝ 2 μ) :=
  (InnerProductSpace.toDual ℝ ((Lp ℝ 2 μ))).symm ((eval x).comp (lift t ht))

omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
theorem inner_row (t : ℝ≥0) (ht : 0 < t) (x : X) (f : (Lp ℝ 2 μ)) :
    inner ℝ (row μ eval lift t ht x) f = eval x (lift t ht f) :=
  InnerProductSpace.toDual_symm_apply

include heval in
omit [Measure.IsOpenPosMeasure μ] in
theorem continuous_row (t : ℝ≥0) (ht : 0 < t) :
    Continuous (row μ eval lift t ht) := by
  change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm
    ((eval x).comp (lift t ht)))
  apply (InnerProductSpace.toDual ℝ ((Lp ℝ 2 μ))).symm.continuous.comp
  exact (ContinuousLinearMap.compL ℝ ((Lp ℝ 2 μ)) V ℝ |>.flip (lift t ht)).continuous.comp heval

include hae hlift in
omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
theorem operator_ae (t : ℝ≥0) (ht : 0 < t) (f : (Lp ℝ 2 μ)) :
    (T t f : X → ℝ) =ᵐ[μ] fun x ↦ inner ℝ (row μ eval lift t ht x) f := by
  have he : j (lift t ht f) = T t f := DFunLike.congr_fun (hlift t ht) f
  simpa only [he, inner_row] using hae (lift t ht f)

include heval hae hlift hsym hadd in
theorem row_add (t s : ℝ≥0) (ht : 0 < t) (x : X) :
    row μ eval lift (t+s) (by positivity) x = T s (row μ eval lift t ht x) := by
  apply ext_inner_right ℝ
  intro f
  rw [hsym]
  have hts : 0 < t+s := by positivity
  have he : T t (T s f) = T (t+s) f := DFunLike.congr_fun (hadd t s) f
  have hae' := (operator_ae μ j eval hae T lift hlift (t+s) hts f).symm.trans
    (he ▸ operator_ae μ j eval hae T lift hlift t ht (T s f))
  have h := Measure.eq_of_ae_eq hae'
    ((continuous_row μ eval heval lift (t+s) hts).inner continuous_const)
    ((continuous_row μ eval heval lift t ht).inner continuous_const)
  exact congrFun h x

private theorem half_pos {t : ℝ≥0} (ht : 0 < t) : 0 < t/2 := by positivity

/-- The heat kernel is the inner product of two actual half-time Riesz rows. -/
def kernel (t : ℝ≥0) (x y : X) : ℝ :=
  if ht : 0 < t then
    inner ℝ (row μ eval lift (t/2) (half_pos ht) x) (row μ eval lift (t/2) (half_pos ht) y)
  else 0

omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
theorem kernel_symm (t : ℝ≥0) (x y : X) :
    kernel μ eval lift t x y = kernel μ eval lift t y x := by
  unfold kernel
  split
  · exact real_inner_comm _ _
  · rfl

include heval in
omit [Measure.IsOpenPosMeasure μ] in
theorem continuous_kernel (t : ℝ≥0) :
    Continuous (fun z : X × X ↦ kernel μ eval lift t z.1 z.2) := by
  by_cases ht : 0 < t
  · simpa only [kernel, dite_eq_left ht, Function.comp_apply] using
      ((continuous_row μ eval heval lift (t/2) (half_pos ht)).comp continuous_fst).inner
        ((continuous_row μ eval heval lift (t/2) (half_pos ht)).comp continuous_snd)
  · simpa only [kernel, dite_eq_right ht] using (continuous_const (y := (0 : ℝ)))

include heval hae hlift hsym hadd in
theorem row_ae (t : ℝ≥0) (ht : 0 < t) (x : X) :
    (row μ eval lift t ht x : X → ℝ) =ᵐ[μ] kernel μ eval lift t x := by
  have hh := half_pos ht
  have he : row μ eval lift t ht x = T (t/2) (row μ eval lift (t/2) hh x) := by
    have h := row_add μ j eval heval hae T lift hlift hsym hadd (t/2) (t/2) hh x
    simpa only [show t / 2 + t / 2 = t by ring] using h
  rw [he]
  refine (operator_ae μ j eval hae T lift hlift (t/2) hh (row μ eval lift (t/2) hh x)).mono ?_
  intro y hy
  rw [hy, kernel, dite_eq_left ht, real_inner_comm]

include heval hae hlift hsym hadd in
theorem kernel_operator_ae (t : ℝ≥0) (ht : 0 < t) (f : (Lp ℝ 2 μ)) :
    (T t f : X → ℝ) =ᵐ[μ] fun x ↦ ∫ y, kernel μ eval lift t x y * f y ∂μ := by
  refine (operator_ae μ j eval hae T lift hlift t ht f).mono ?_
  intro x hx
  refine hx.trans ?_
  change inner ℝ (row μ eval lift t ht x) f = ∫ y, kernel μ eval lift t x y * f y ∂μ
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  exact integral_congr_ae ((row_ae μ j eval heval hae T lift hlift hsym hadd t ht x).mono
    (fun y hy ↦ congrArg (fun r : ℝ ↦ r * f y) hy))

include heval hae hlift hsym hadd in
theorem kernel_add (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    kernel μ eval lift (s+t) x y =
      inner ℝ (row μ eval lift s hs x) (row μ eval lift t ht y) := by
  have hst : 0 < s+t := by positivity
  have he := row_add μ j eval heval hae T lift hlift hsym hadd s t hs x
  have hae' := (row_ae μ j eval heval hae T lift hlift hsym hadd (s+t) hst x).symm.trans
    (he ▸ operator_ae μ j eval hae T lift hlift t ht (row μ eval lift s hs x))
  have hae'' : kernel μ eval lift (s+t) x =ᵐ[μ]
      fun y ↦ inner ℝ (row μ eval lift s hs x) (row μ eval lift t ht y) :=
    hae'.mono (fun _ h ↦ h.trans (real_inner_comm _ _))
  have hleft : Continuous (kernel μ eval lift (s+t) x) :=
    (continuous_kernel μ eval heval lift (s+t)).comp (continuous_const.prodMk continuous_id)
  have hright : Continuous (fun y ↦ inner ℝ (row μ eval lift s hs x)
      (row μ eval lift t ht y)) :=
    continuous_const.inner (continuous_row μ eval heval lift t ht)
  exact congrFun (Measure.eq_of_ae_eq hae'' hleft hright) y

include heval hae hlift hsym hadd in
theorem chapman_kolmogorov (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    Integrable (fun z ↦ kernel μ eval lift s x z * kernel μ eval lift t z y) μ ∧
      (∫ z, kernel μ eval lift s x z * kernel μ eval lift t z y ∂μ) =
        kernel μ eval lift (s+t) x y := by
  have h : (fun z ↦ row μ eval lift s hs x z * row μ eval lift t ht y z) =ᵐ[μ]
      fun z ↦ kernel μ eval lift s x z * kernel μ eval lift t z y := by
    filter_upwards [row_ae μ j eval heval hae T lift hlift hsym hadd s hs x,
      row_ae μ j eval heval hae T lift hlift hsym hadd t ht y] with z hx hy
    rw [hx, hy, kernel_symm μ eval lift t y z]
  refine ⟨(PAM.L2Pairing.integrable_mul _ _).congr h, ?_⟩
  rw [integral_congr_ae h.symm, ← PAM.L2Pairing.inner_eq_integral_mul]
  exact (kernel_add μ j eval heval hae T lift hlift hsym hadd s t hs ht x y).symm

variable (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)

include hc hcon in
omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
private theorem continuous_action : Continuous (fun z : (Lp ℝ 2 μ) × ℝ≥0 ↦ T z.2 z.1) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1 hc
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simpa only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul] using hcon t (f-g)

include heval hae hlift hsym hadd hc hcon in
theorem continuous_positive_rows :
    Continuous (fun z : {t : ℝ≥0 // 0 < t} × X ↦ row μ eval lift z.1.val z.1.property z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let a : ℝ≥0 := z.1.val / 2
  have ha : 0 < a := half_pos z.1.property
  have hlt : a < z.1.val := div_lt_self z.1.property (by norm_num)
  have hval : Continuous (fun w : {t : ℝ≥0 // 0 < t} × X ↦ w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have ha' : ∀ᶠ w in 𝓝 z, a < w.1.val :=
    hval.continuousAt.eventually (eventually_gt_nhds hlt)
  have hF : Continuous (fun w : {t : ℝ≥0 // 0 < t} × X ↦
      T (w.1.val-a) (row μ eval lift a ha w.2)) := by
    simpa only [Function.comp_def, Pi.sub_apply] using (continuous_action μ T hc hcon).comp
      (((continuous_row μ eval heval lift a ha).comp continuous_snd).prodMk
        (hval.sub continuous_const))
  apply hF.continuousAt.congr
  filter_upwards [ha'] with w hw
  have h := row_add μ j eval heval hae T lift hlift hsym hadd a (w.1.val-a) ha w.2
  simpa only [add_tsub_cancel_of_le hw.le] using h.symm

include heval hae hlift hsym hadd hc hcon in
theorem continuous_positive_kernel :
    Continuous (fun z : {t : ℝ≥0 // 0 < t} × (X × X) ↦
      kernel μ eval lift z.1.val z.2.1 z.2.2) := by
  let half (t : {t : ℝ≥0 // 0 < t}) : {t : ℝ≥0 // 0 < t} := ⟨t.val/2, half_pos t.property⟩
  have hhalf : Continuous half :=
    (continuous_subtype_val.div_const 2).subtype_mk _
  have h := continuous_positive_rows μ j eval heval hae T lift hlift hsym hadd hc hcon
  have m₁ : Continuous (fun z : {t : ℝ≥0 // 0 < t} × (X × X) ↦ (half z.1, z.2.1)) :=
    (hhalf.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have m₂ : Continuous (fun z : {t : ℝ≥0 // 0 < t} × (X × X) ↦ (half z.1, z.2.2)) :=
    (hhalf.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
  have h₁ := h.comp m₁
  have h₂ := h.comp m₂
  simpa only [Function.comp_apply, kernel, dite_eq_left (Subtype.property _), half] using h₁.inner h₂

/-- Full support turns an almost-everywhere scalar inequality into a pointwise one. -/
private theorem all_nonneg_of_ae (g : X → ℝ) (hg : Continuous g)
    (he : ∀ᵐ x ∂μ, 0 ≤ g x) (x : X) : 0 ≤ g x := by
  have h := Measure.eq_of_ae_eq (he.mono fun _ h ↦ max_eq_right h)
    (continuous_const.max hg) hg
  exact max_eq_right_iff.mp (congrFun h x)

variable (hpos : ∀ t (f : Lp ℝ 2 μ), (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T t f x)

include heval hae hlift hsym hadd hpos in
theorem kernel_nonneg (t : ℝ≥0) (ht : 0 < t) (x y : X) :
    0 ≤ kernel μ eval lift t x y := by
  let r := row μ eval lift t ht x
  let f := Lp.negPart r
  have hf : ∀ᵐ z ∂μ, 0 ≤ f z := (Lp.coeFn_negPart_eq_max r).mono
    (fun _ h ↦ h.symm ▸ le_max_right _ _)
  have hnonneg : 0 ≤ inner ℝ r f := by
    apply all_nonneg_of_ae μ (fun z ↦ inner ℝ (row μ eval lift t ht z) f) _ _ x
    · exact (continuous_row μ eval heval lift t ht).inner continuous_const
    · filter_upwards [hpos t f hf, operator_ae μ j eval hae T lift hlift t ht f] with z h₁ h₂
      exact h₂ ▸ h₁
  have hprod : (fun z ↦ r z * f z) =ᵐ[μ] fun z ↦ -(f z * f z) := by
    filter_upwards [Lp.coeFn_negPart_eq_max r] with z hz
    change f z = max (-r z) 0 at hz
    by_cases hr : 0 ≤ r z
    · simp only [hz, max_eq_right (neg_nonpos.mpr hr), mul_zero, neg_zero]
    · rw [hz, max_eq_left (neg_nonneg.mpr (le_of_not_ge hr))]
      ring
  have hinner : inner ℝ r f = -(‖f‖^2) := by
    rw [PAM.L2Pairing.inner_eq_integral_mul, integral_congr_ae hprod, integral_neg,
      ← PAM.L2Pairing.inner_eq_integral_mul, real_inner_self_eq_norm_sq]
  have hf0 : f = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg f])
  have hrnonneg : ∀ᵐ z ∂μ, 0 ≤ r z := by
    filter_upwards [Lp.coeFn_negPart_eq_max r, Lp.coeFn_zero ℝ (2 : ℝ≥0∞) μ] with z hn h0
    change f z = max (-r z) 0 at hn
    rw [hf0, h0, Pi.zero_apply] at hn
    exact neg_nonpos.mp (max_eq_right_iff.mp hn.symm)
  apply all_nonneg_of_ae μ (kernel μ eval lift t x)
    ((continuous_kernel μ eval heval lift t).comp (continuous_const.prodMk continuous_id)) _ y
  filter_upwards [row_ae μ j eval heval hae T lift hlift hsym hadd t ht x, hrnonneg] with z hz h
  exact hz ▸ h

omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
theorem norm_row_le_of_bound (t : ℝ≥0) (ht : 0 < t) (x : X) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : Lp ℝ 2 μ, |eval x (lift t ht f)| ≤ C * ‖f‖) :
    ‖row μ eval lift t ht x‖ ≤ C := by
  let r := row μ eval lift t ht x
  have he := h r
  rw [← inner_row μ eval lift t ht x r] at he
  change |inner ℝ r r| ≤ C * ‖r‖ at he
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at he
  by_cases hr : ‖r‖ = 0
  · change ‖r‖ ≤ C
    rwa [hr]
  · exact le_of_mul_le_mul_right he (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr))

omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
theorem kernel_abs_le_of_bound (t : ℝ≥0) (ht : 0 < t) (x y : X)
    (Cx Cy : ℝ) (hx : 0 ≤ Cx) (hy : 0 ≤ Cy)
    (h₁ : ∀ f : Lp ℝ 2 μ, |eval x (lift (t/2) (half_pos ht) f)| ≤ Cx * ‖f‖)
    (h₂ : ∀ f : Lp ℝ 2 μ, |eval y (lift (t/2) (half_pos ht) f)| ≤ Cy * ‖f‖) :
    |kernel μ eval lift t x y| ≤ Cx * Cy := by
  rw [kernel, dite_eq_left ht]
  calc
    _ ≤ ‖row μ eval lift (t/2) (half_pos ht) x‖ *
        ‖row μ eval lift (t/2) (half_pos ht) y‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ)
        (row μ eval lift (t/2) (half_pos ht) x) (row μ eval lift (t/2) (half_pos ht) y)
    _ ≤ Cx * Cy := mul_le_mul (norm_row_le_of_bound μ eval lift _ _ _ _ hx h₁)
      (norm_row_le_of_bound μ eval lift _ _ _ _ hy h₂) (norm_nonneg _) hx

/-- Real-time kernel with the original source's prescribed zero extension. -/
def realKernel (t : ℝ) (x y : X) : ℝ :=
  PositiveTimeHeat.zeroExtend (fun s ↦ kernel μ eval lift s.toNNReal) t x y

omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
theorem realKernel_pos {t : ℝ} (ht : 0 < t) (x y : X) :
    realKernel μ eval lift t x y = kernel μ eval lift t.toNNReal x y := by
  exact PositiveTimeHeat.zeroExtend_of_pos _ ht x y

include heval hae hlift hsym hadd hc hcon in
theorem continuousOn_realKernel :
    ContinuousOn (fun z : ℝ × (X × X) ↦ realKernel μ eval lift z.1 z.2.1 z.2.2)
      {z | 0 < z.1} := by
  let D : Set (ℝ × (X × X)) := {z | 0 < z.1}
  have h : ContinuousOn (fun z : ℝ × (X × X) ↦ kernel μ eval lift z.1.toNNReal z.2.1 z.2.2) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have m₁ : Continuous (fun z : D ↦
        (⟨z.val.1.toNNReal, Real.toNNReal_pos.mpr (show 0 < z.val.1 from z.property)⟩ :
          {s : ℝ≥0 // 0 < s})) :=
      (continuous_real_toNNReal.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
    have m₂ : Continuous (fun z : D ↦ z.val.2) :=
      continuous_snd.comp continuous_subtype_val
    simpa only [Function.comp_def, Set.domRestrict_eq] using
      (continuous_positive_kernel μ j eval heval hae T lift hlift hsym hadd hc hcon).comp
        (m₁.prodMk m₂)
  exact h.congr (fun z hz ↦ realKernel_pos μ eval lift hz z.2.1 z.2.2)

include heval hae hlift hsym hadd hc hcon in
theorem measurable_realKernel [TopologicalSpace.MetrizableSpace X] [BorelSpace X] [SecondCountableTopology X] :
    Measurable (fun z : ℝ × (X × X) ↦ realKernel μ eval lift z.1 z.2.1 z.2.2) := by
  have h := (continuousOn_realKernel μ j eval heval hae T lift hlift hsym hadd hc hcon).measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : ℝ × (X × X) ↦ (0 : ℝ)) {z | 0 < z.1}ᶜ)
    (measurableSet_lt measurable_const measurable_fst)
  convert h using 1
  ext z
  by_cases hz : 0 < z.1
  · simp only [Set.piecewise, Set.mem_ofPred_eq, ite_eq_left hz]
  · simp only [Set.piecewise, Set.mem_ofPred_eq, ite_eq_right hz, realKernel,
      PositiveTimeHeat.zeroExtend_of_nonpos _ (le_of_not_gt hz)]

omit [TopologicalSpace X] [Measure.IsOpenPosMeasure μ] in
theorem realKernel_symm (t : ℝ) (x y : X) :
    realKernel μ eval lift t x y = realKernel μ eval lift t y x :=
  PositiveTimeHeat.symmetric _ (fun t _ ↦ kernel_symm μ eval lift t.toNNReal) t x y

include heval hae hlift hsym hadd hpos in
theorem realKernel_nonneg (t : ℝ) (ht : 0 < t) (x y : X) :
    0 ≤ realKernel μ eval lift t x y := by
  rw [realKernel_pos μ eval lift ht]
  exact kernel_nonneg μ j eval heval hae T lift hlift hsym hadd hpos t.toNNReal
    (Real.toNNReal_pos.mpr ht) x y

include heval hae hlift hsym hadd in
theorem realKernel_operator_ae (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    (T t.toNNReal f : X → ℝ) =ᵐ[μ] fun x ↦ ∫ y, realKernel μ eval lift t x y * f y ∂μ := by
  simpa only [realKernel_pos μ eval lift ht] using
    kernel_operator_ae μ j eval heval hae T lift hlift hsym hadd t.toNNReal
      (Real.toNNReal_pos.mpr ht) f

include heval hae hlift hsym hadd in
theorem realKernel_chapman_kolmogorov (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    Integrable (fun z ↦ realKernel μ eval lift s x z * realKernel μ eval lift t z y) μ ∧
      (∫ z, realKernel μ eval lift s x z * realKernel μ eval lift t z y ∂μ) =
        realKernel μ eval lift (s+t) x y := by
  simpa only [realKernel_pos μ eval lift hs, realKernel_pos μ eval lift ht,
    realKernel_pos μ eval lift (add_pos hs ht), Real.toNNReal_add hs.le ht.le] using
    chapman_kolmogorov μ j eval heval hae T lift hlift hsym hadd s.toNNReal t.toNNReal
      (Real.toNNReal_pos.mpr hs) (Real.toNNReal_pos.mpr ht) x y

end BCCK.ClosedFormHeatKernel
