module
public import BCCK.WhiteRestartLateTarget
public import BCCK.FundamentalWhiteZero

/-! The genuine original white cutoff equation after a positive restart of the zero-start kernel. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRestartMild

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "Z" => FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "D₀" => WhiteCanonicalRestartFields.directField μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "C₀" => WhiteCanonicalRestartFields.composedField μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "g₀" => WhiteCanonicalRestartFields.initial μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "I" => GivenChronologicalCreation.integral D basis
local notation "V" => FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "W" => FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu D basis

/-- At absolute start zero, the canonical field solves the actual random-profile
post-restart mild equation on the same white noise. -/
theorem direct (a B : ℝ) (ha : 0 < a) (hB : a < B) (y : X) :
    WhiteBoundedRestart.Solves μ p D basis β a B (D₀ 0 a B le_rfl ha hB y)
      (g₀ 0 a le_rfl ha y) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  intro T hT x
  obtain ⟨e,he,hfield⟩ := WhiteCanonicalRestartFields.exists_endpoint_term μ p heat r dw c C
    hc hC hr1 hu D basis 0 a B le_rfl ha (D₀ 0 a B le_rfl ha hB y) T hT x
  refine ⟨e,he,hfield,?_⟩
  let A : ℝ≥0 := ⟨a,ha.le⟩
  have hAT : A < T := NNReal.coe_lt_coe.mp hT.1
  have ht : 0 < (T:ℝ) := ha.trans hT.1
  obtain ⟨u,hU⟩ := WhiteRestartFullTarget.exists_total μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis T ht x y
  let f : Ω → ℝ := fun ω ↦ Z 0 le_rfl (⟨((T:ℝ)-0,(x,y)),sub_pos.mpr ht⟩,ω)
  let k := p T x y
  have hm := (WhiteRestartEarlyHeat.conditional μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis 0 a T le_rfl ha hT.1 x y).2.2
  have hCond : P[f | D.filtration A] =ᵐ[P]
      BoundedRestartField.heatInitial μ p (g₀ 0 a le_rfl ha y) a T x := by
    have hA : a.toNNReal = A := Real.toNNReal_of_nonneg ha.le
    change P[f | D.filtration a.toNNReal] =ᵐ[P]
      BoundedRestartField.heatInitial μ p (g₀ 0 a le_rfl ha y) a T x at hm
    simpa only [hA] using hm
  have hLate := WhiteRestartLateTarget.target_eq μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis A T ha hAT x y u hU e he hfield
  have hDecomp := OriginalRestartCutoff.conditional_decomposition D basis u A T hAT.le
    (WhiteRestartFullTarget.support_total μ p heat β r dw c C hc hC hr hr1 hu D basis T ht x y u hU)
  have hEqI := WhiteRestartFullTarget.integral_total μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis T ht x y u hU
  have hZero : W 0 T ht x y =ᵐ[P] fun _ ↦ k :=
    FundamentalWhiteZero.integral_zero_ae μ p β heat r C hr hr1 hC.le
      (FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu) D basis T ht x y
  have hV : f =ᵐ[P] V T ht x y := by
    dsimp only [f]
    rw [WhiteRestartLateTarget.zero_field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis]
    simpa only [sub_zero] using (FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw
      hc hC hr hr1 hl hu D basis ⟨((T:ℝ),(x,y)),ht⟩)
  have hFI : f =ᵐ[P] fun ω ↦ k + I u ω := by
    filter_upwards [hV,hZero,Lp.coeFn_sub (V T ht x y) (W 0 T ht x y)] with ω hV hZero hSub
    simp only [Pi.sub_apply] at hSub
    rw [hEqI,hSub,hV,hZero]
    ring
  have hExpAdd : P[f | D.filtration A] =ᵐ[P] fun ω ↦ k + P[(I u : Ω → ℝ) | D.filtration A] ω := by
    have h := condExp_add (integrable_const k)
      ((Lp.memLp (I u)).integrable (by norm_num)) (D.filtration A)
    rw [condExp_const (D.filtration.le A)] at h
    exact (condExp_congr_ae hFI).trans h
  have hI : I (OriginalRestartCutoff.late D A u) =ᵐ[P]
      fun ω ↦ β * WhiteScalarTerms.value basis e ω := by
    rw [hLate,map_smul]
    filter_upwards [Lp.coeFn_smul β (I (WhiteScalarTerms.target basis e)),
      WhiteScalarTerms.value_ae basis e] with ω h hV
    rw [h]
    change β * I (WhiteScalarTerms.target basis e) ω = _
    rw [hV]
  change (fun ω ↦ (D₀ 0 a B le_rfl ha hB y).value (((T:ℝ),ω),x)) =ᵐ[P] _
  have hDir : (fun ω ↦ (D₀ 0 a B le_rfl ha hB y).value (((T:ℝ),ω),x)) = f := by
    funext ω
    simp only [WhiteCanonicalRestartFields.directField, WhiteCanonicalRestartFields.direct,
      dite_eq_left hT.1, f]
  rw [hDir]
  filter_upwards [hFI,hExpAdd,hCond,hDecomp,hI] with ω hFI hA hC' hD hI
  linarith

/-- The actual composed field satisfies the same original zero-start restart equation. -/
theorem composed (a B : ℝ) (ha : 0 < a) (hB : a < B) (y : X) :
    WhiteBoundedRestart.Solves μ p D basis β a B (C₀ 0 a B le_rfl ha hB y)
      (g₀ 0 a le_rfl ha y) :=
  (WhiteCanonicalRestartFields.solves_iff μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    0 a B le_rfl ha hB y).mp (direct μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a B ha hB y)

end BCCK.WhiteRestartMild
