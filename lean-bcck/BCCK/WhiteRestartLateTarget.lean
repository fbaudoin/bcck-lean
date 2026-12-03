module
public import BCCK.WhiteRestartSampleRead
public import BCCK.WhiteRestartFullTarget
public import BCCK.WhiteCanonicalRestartFields
public import BCCK.WhiteRestartEarlyHeat

/-! The white original post-restart target is the summed late chronological contribution. -/

@[expose] public section
open MeasureTheory Filter Set UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRestartLateTarget
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "J" => FundamentalWhitePast.chronological μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "I" => FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu D basis



local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "Z" => FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "D₀" => WhiteCanonicalRestartFields.direct μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "F₀" => FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "V" => FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "Γ" => fun T hT x y n ↦ GivenChronologicalCreation.lift D basis n (J n T hT x y)
local notation "Ξ" => SampleL2Sections.equivalence Time P μ

variable [BorelSpace X] [SecondCountableTopology X]

theorem zero_field :
    Z 0 le_rfl = F₀ := by
  unfold FundamentalWhiteInterval.field
  simp only [TemporalShiftComposition.shift_zero,TemporalShiftComposition.data_id]

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem late_order_ae (a T : ℝ≥0) (hT : 0 < (T:ℝ))
    (x y : X) (n : ℕ) :
    (OriginalRestartCutoff.late D a (Γ (T:ℝ) hT x y n)).val =ᵐ[(Time).prod P]
      (fun q ↦ if q.1 ∈ Ioc a T then (Γ (T:ℝ) hT x y n).val q else 0) := by
  let v := Γ (T:ℝ) hT x y n
  filter_upwards [OriginalRestartCutoff.late_ae D a v,
    WhiteRestartFullTarget.support_order μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y n] with q hLate hTgt
  change (OriginalRestartCutoff.late D a v).val q = _
  rw [hLate]
  by_cases hqa : q.1 ∈ Ioc (0:ℝ≥0) a
  · have hnot : q.1 ∉ Ioc a T := fun h ↦ (not_lt_of_ge hqa.2) h.1
    have hqa' : q ∈ Ioc (0:ℝ≥0) a ×ˢ (univ : Set Ω) := ⟨hqa,mem_univ _⟩
    simp only [ite_eq_left hqa',ite_eq_right hnot]
  · have hqa' : q ∉ Ioc (0:ℝ≥0) a ×ˢ (univ : Set Ω) := fun h ↦ hqa h.1
    rw [ite_eq_right hqa']
    by_cases hqT : q.1 ∈ Ioc a T
    · exact (ite_eq_left hqT).symm
    · have ho : q ∉ Ioc (0:ℝ≥0) T ×ˢ (univ : Set Ω) := fun h ↦
        hqT ⟨lt_of_not_ge (fun hl ↦ hqa ⟨h.1.1,hl⟩),h.1.2⟩
      rw [indicator_of_notMem ho] at hTgt
      rw [ite_eq_right hqT]
      exact hTgt.symm

include hdw hl in
/-- The actual late piece of the complete ordered series is beta times the literal
post-restart Itô target for the original zero-start fundamental field. -/
theorem target_eq (a T : ℝ≥0) (ha : 0 < (a:ℝ)) (haT : a < T) (x y : X)
    (u : GivenChronologicalCreation.Target D)
    (hU : HasSum (Γ (T:ℝ) (ha.trans (show (a:ℝ) < T from NNReal.coe_lt_coe.mpr haT)) x y) u)
    (e : WhiteScalarTerms.Term μ D) (he : e.horizon = T)
    (hfield : e.field = RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x)
      (D₀ 0 a le_rfl ha y)) :
    OriginalRestartCutoff.late D a u
      = β • WhiteScalarTerms.target basis e := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let : NullSingletonClass Time := ⟨PAM.HilbertStepLp.timeMeasure_singleton⟩
  let : MeasurableSpace (Lp ℝ 2 P) := borel _
  let : BorelSpace (Lp ℝ 2 P) := ⟨rfl⟩
  have hT : 0 < (T:ℝ) := ha.trans (NNReal.coe_lt_coe.mpr haT)
  let lateTarget := OriginalRestartCutoff.late D a u
  let B := Ξ (WhiteScalarTerms.target basis e).val
  let R := β • B
  let Cn := fun n ↦ Ξ (OriginalRestartCutoff.late D a (Γ (T:ℝ) hT x y n)).val
  have hSum₀ : HasSum Cn (Ξ lateTarget.val) :=
    (((Ξ).toLinearIsometry.toContinuousLinearMap.comp
      (GivenChronologicalCreation.Target D).subtypeL).comp
      (OriginalRestartCutoff.late D a)).hasSum
        hU
  have hRaw := WhiteRestartSampleRead.read_physical Time P μ (WhiteScalarTerms.target basis e).val
    (WhiteScalarTerms.physical e) (WhiteScalarTerms.target_ae basis e)
  have hOrders : ∀ᵐ q ∂(Time).prod μ, ∀ n,
      Cn n q = if q.1 ∈ Ioc a T then Ξ (Γ (T:ℝ) hT x y n).val q else 0 := by
    apply ae_all_iff.mpr
    intro n
    exact WhiteRestartSampleRead.samples_cut Time P μ (Ioc a T) measurableSet_Ioc _ _
      (late_order_ae μ p heat β r dw c C hc hC hr hr1 hu D basis a T hT x y n)
  have hS := ae_all_iff.mpr (fun n ↦ FundamentalWhiteRestartSamples.sample_inside μ p heat β r dw c C hc hC hr hr1 hu D basis n T hT x y)
  have hScalar := Measure.ae_ae_of_ae_prod (Lp.coeFn_smul β B)
  have hOrder := Measure.ae_ae_of_ae_prod hOrders
  have hRead := Measure.ae_ae_of_ae_prod hRaw
  have hSamples : ∀ᵐ t ∂Time, ∀ᵐ z ∂μ,
      HasSum (fun n ↦ Cn n (t,z)) (R (t,z)) := by
    filter_upwards [hS,hOrder,hRead,hScalar,(Time).ae_ne T] with s hS hOrder hRead hScalar hne
    by_cases hs : s ∈ Ioc a T
    · have hpos : 0 < (s:ℝ) := ha.trans (NNReal.coe_lt_coe.mpr hs.1)
      have hlt : (s:ℝ) < T := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hs.2 hne)
      have hs' : a < (s:ℝ) := NNReal.coe_lt_coe.mpr hs.1
      have hReadout := ae_all_iff.mpr (fun n ↦ hS n hpos hlt)
      filter_upwards [hReadout,hOrder,hRead,hScalar] with z hReadout hOrder hRead hScalar
      have hB : B (s,z) = p ((T:ℝ)-s) x z • V (s:ℝ) hpos z y := by
        apply Lp.ext
        filter_upwards [hRead,FundamentalWhiteJoint.field_ae p β μ heat r dw c C
          hdw hc hC hr hr1 hl hu D basis ⟨((s:ℝ),(z,y)),hpos⟩,
          Lp.coeFn_smul (p ((T:ℝ)-s) x z) (V (s:ℝ) hpos z y)] with ω hR hv hw
        change B (s,z) ω = (p ((T:ℝ)-s) x z • V (s:ℝ) hpos z y) ω
        change B (s,z) ω = WhiteScalarTerms.physical e ((s,ω),z) at hR
        rw [hR,hw]
        simp only [WhiteScalarTerms.physical,WhiteScalarProduct.physical,WhiteScalarProduct.cutoff,
          WhiteScalarProduct.timeMap,he,hfield,ite_eq_left (show (s:ℝ) ≤ T from hlt.le),
          RandomCovarianceEnergy.temporalWeighted,AdditiveHeatConvolution.kernel,
          ite_eq_left (show (s:ℝ) ∈ Ioo 0 (T:ℝ) from ⟨hpos,hlt⟩),
          WhiteCanonicalRestartFields.direct,dite_eq_left hs',sub_zero,
          zero_field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis,hv,Pi.smul_apply,smul_eq_mul]
      have hCoeff (n : ℕ) : Cn n (s,z) =
          (β*p ((T:ℝ)-s) x z) • I n (s:ℝ) hpos z y := by
        exact (hOrder n).trans ((ite_eq_left hs).trans (hReadout n))
      change HasSum _ (R (s,z))
      have hV := (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis (s:ℝ) hpos z y).const_smul
        (β*p ((T:ℝ)-s) x z)
      rw [show R (s,z) = β • B (s,z) from hScalar,hB,smul_smul]
      exact hV.congr_fun hCoeff
    · filter_upwards [hOrder,hRead,hScalar] with z hOrder hRead hScalar
      have hB : B (s,z) = 0 := by
        apply Lp.ext
        filter_upwards [hRead,Lp.coeFn_zero ℝ 2 P] with ω hr hz
        rw [hz]
        change B (s,z) ω = WhiteScalarTerms.physical e ((s,ω),z) at hr
        rw [hr]
        by_cases hst : s ≤ T
        · have hn' : ¬ a < (s:ℝ) := fun h ↦ hs ⟨NNReal.coe_lt_coe.mp h,hst⟩
          simp only [WhiteScalarTerms.physical,WhiteScalarProduct.physical,WhiteScalarProduct.cutoff,
            WhiteScalarProduct.timeMap,he,hfield,ite_eq_left (NNReal.coe_le_coe.mpr hst),
            RandomCovarianceEnergy.temporalWeighted,WhiteCanonicalRestartFields.direct,
            dite_eq_right hn',mul_zero,Pi.zero_apply]
        · simp only [WhiteScalarTerms.physical,WhiteScalarProduct.physical,WhiteScalarProduct.cutoff,
            WhiteScalarProduct.timeMap,he,ite_eq_right (fun h : (s:ℝ) ≤ T ↦ hst (NNReal.coe_le_coe.mp h)),Pi.zero_apply]
      rw [show R (s,z) = β • B (s,z) from hScalar,hB,smul_zero]
      apply hasSum_zero.congr_fun
      intro n
      exact (hOrder n).trans (ite_eq_right hs)
  have hPointwise : ∀ᵐ q ∂(Time).prod μ,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Cn k q) atTop (𝓝 (R q)) := by
    have hM (n : ℕ) : Measurable (fun q : ℝ≥0 × X ↦ dist
        (∑ k ∈ Finset.range n, Cn k q) (R q)) :=
      ((Finset.stronglyMeasurable_fun_sum (Finset.range n)
        (fun k _ ↦ Lp.stronglyMeasurable (Cn k))).dist (Lp.stronglyMeasurable R)).measurable
    have hSet : MeasurableSet {q : ℝ≥0 × X |
        Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Cn k q) atTop (𝓝 (R q))} := by
      have he : {q : ℝ≥0 × X | Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Cn k q) atTop (𝓝 (R q))}
          = {q : ℝ≥0 × X | Tendsto (fun n ↦ dist (∑ k ∈ Finset.range n, Cn k q) (R q)) atTop (𝓝 (0:ℝ))} := by
        ext q
        exact tendsto_iff_dist_tendsto_zero
      rw [he]
      exact measurableSet_tendsto (𝓝 (0:ℝ)) hM
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    exact hSamples.mono fun _ ht ↦ ht.mono fun _ hs ↦ hs.tendsto_sum_nat
  have hRep : ∀ᵐ q ∂(Time).prod μ, ∀ n,
      (∑ k ∈ Finset.range n, Cn k) q = ∑ k ∈ Finset.range n, Cn k q :=
    ae_all_iff.mpr (fun n ↦ Lp.coeFn_fun_finsetSum (Finset.range n) Cn)
  have hEq := L2SectionLimit.ae_eq_of_limit ((Time).prod μ)
    (fun n ↦ ∑ k ∈ Finset.range n, Cn k) (Ξ lateTarget.val) R hSum₀.tendsto_sum_nat
    (by
      filter_upwards [hPointwise,hRep] with q hP hR
      exact hP.congr' (Eventually.of_forall (fun n ↦ (hR n).symm)))
  apply Subtype.ext
  apply (Ξ).injective
  have hh : Ξ (β • WhiteScalarTerms.target basis e).val = R :=
    (Ξ).map_smul β (WhiteScalarTerms.target basis e).val
  exact (Lp.ext hEq).trans hh.symm

end BCCK.WhiteRestartLateTarget
