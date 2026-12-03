module
public import BCCK.NonnegativeKernelOperatorLaw
public import BCCK.WhiteNonnegativeKernel

/-! # Stationarity of the actual nonnegative white interval operators -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteKernelOperatorStationary
open FundamentalWhiteJoint

variable {X Ω I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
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

local notation "K" => WhiteNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "Z" => FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "shifted" => fun a ha ↦ IsonormalTimeTransport.data (P := P) D (TemporalExtension.shift (H := Lp ℝ 2 μ) a ha)
local notation "S" => fun d ↦ FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu d basis

/-- The actual extended nonnegative white solution operator is stationary in product law. -/
theorem stationary (a t : ℝ) (ha : 0 ≤ a) (hat : a < t)
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ NonnegativeKernelOperator.apply μ (K a t ha hat) (f i) (x i,ω))
      (fun ω i ↦ NonnegativeKernelOperator.apply μ (K 0 (t-a) le_rfl (sub_pos.mpr hat)) (f i) (x i,ω)) P P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let T := t-a
  have hT : 0 < T := sub_pos.mpr hat
  let B := fun q : X × X ↦ (⟨(T,q),hT⟩ : Parameter X)
  have hB : Measurable B := (measurable_const.prodMk measurable_id).subtype_mk
  let d : IsonormalData.Data (Lp ℝ 2 μ) Ω P := shifted a ha
  let d₀ : IsonormalData.Data (Lp ℝ 2 μ) Ω P := shifted 0 (show (0:ℝ) ≤ 0 from le_rfl)
  let F := fun q : (X × X) × Ω ↦ Z a ha (B q.1,q.2)
  let G := fun q : (X × X) × Ω ↦ Z 0 le_rfl (B q.1,q.2)
  let u : X × X → Lp ℝ 2 P := fun q : X × X ↦ S d T hT q.1 q.2
  let v : X × X → Lp ℝ 2 P := fun q : X × X ↦ S d₀ T hT q.1 q.2
  have hBprod : Measurable (fun w : (X × X) × Ω ↦ (B w.1,w.2)) :=
    (hB.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable F := (FundamentalWhiteInterval.measurable_field (P := P) μ p heat β r dw c C hdw hc hC hr hr1 hl hu
    D basis a ha).comp hBprod
  have hG : Measurable G := (FundamentalWhiteInterval.measurable_field (P := P) μ p heat β r dw c C hdw hc hC hr hr1 hl hu
    D basis 0 le_rfl).comp hBprod
  have hLa := FundamentalWhiteInterval.stationary (P := P) μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a ha T hT
  have hL₀ := FundamentalWhiteInterval.stationary (P := P) μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis 0 le_rfl T hT
  have hLaw : IdentDistrib (fun ω q ↦ F (q,ω)) (fun ω q ↦ G (q,ω)) P P :=
    hLa.symm.trans hL₀
  have hU := (FundamentalWhiteJoint.stronglyMeasurable_value (P := P) p β μ heat r dw c C hdw hc hC hr hr1
    hl hu d basis).comp_measurable hB
  have hV := (FundamentalWhiteJoint.stronglyMeasurable_value (P := P) p β μ heat r dw c C hdw hc hC hr hr1
    hl hu d₀ basis).comp_measurable hB
  change StronglyMeasurable u at hU
  change StronglyMeasurable v at hV
  have hFu (q : X × X) := FundamentalWhiteJoint.field_ae (P := P) p β μ heat r dw c C hdw hc hC hr hr1 hl hu d basis (B q)
  have hGv (q : X × X) := FundamentalWhiteJoint.field_ae (P := P) p β μ heat r dw c C hdw hc hC hr hr1 hl hu d₀ basis (B q)
  have h := NonnegativeKernelOperatorLaw.of_joint_slices μ P F G hF hG hLaw u v hU hV hFu hGv f hf x
  have hLeft : (fun q ↦ ENNReal.ofReal (max 0 (F q))) = K a t ha hat := rfl
  have hRight : (fun q ↦ ENNReal.ofReal (max 0 (G q))) =
      K 0 (t-a) le_rfl (sub_pos.mpr hat) := by
    funext q
    have hParam : (⟨(T,q.1),hT⟩ : Parameter X) =
        ⟨(T-0,q.1),sub_pos.mpr hT⟩ := by
      apply Subtype.ext
      exact Prod.ext (sub_zero T).symm rfl
    change ENNReal.ofReal (max 0 (Z 0 le_rfl (⟨(T,q.1),hT⟩,q.2))) =
      ENNReal.ofReal (max 0 (Z 0 le_rfl (⟨(T-0,q.1),sub_pos.mpr hT⟩,q.2)))
    rw [hParam]
  rw [hLeft,hRight] at h
  exact h

/-- The law is independent of the jointly measurable versions chosen on the two intervals. -/
theorem stationary_of_versions (a t : ℝ) (ha : 0 ≤ a) (hat : a < t)
    (F G : (X × X) × Ω → ℝ≥0∞) (hmF : Measurable F) (hmG : Measurable G)
    (hF : ∀ x y, (fun ω ↦ F ((x,y),ω)) =ᵐ[P] fun ω ↦ K a t ha hat ((x,y),ω))
    (hG : ∀ x y, (fun ω ↦ G ((x,y),ω)) =ᵐ[P]
      fun ω ↦ K 0 (t-a) le_rfl (sub_pos.mpr hat) ((x,y),ω))
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ NonnegativeKernelOperator.apply μ F (f i) (x i,ω))
      (fun ω i ↦ NonnegativeKernelOperator.apply μ G (f i) (x i,ω)) P P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let L := K a t ha hat
  let R := K 0 (t-a) le_rfl (sub_pos.mpr hat)
  have hL : Measurable L := WhiteNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a t ha hat
  have hR : Measurable R :=
    WhiteNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis 0 (t-a) le_rfl (sub_pos.mpr hat)
  exact (NonnegativeKernelOperatorLaw.congr μ P F L hmF hL hF f hf x).trans
    ((stationary μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a t ha hat f hf x).trans
      (NonnegativeKernelOperatorLaw.congr μ P G R hmG hR hG f hf x).symm)

end BCCK.WhiteKernelOperatorStationary
