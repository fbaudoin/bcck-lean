module
public import BCCK.RestartWhitePhysicalLag
public import BCCK.RestartIntegralLag
public import BCCK.WhiteCanonicalRestartFields

/-! Translating a white restart equation to the full original absolute clock. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRestartTranslation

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


local notation "Z" => fun (D₀ : IsonormalData.Data (Lp ℝ 2 μ) Ω P) ↦
  FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D₀ basis
local notation "F" => fun (D₀ : IsonormalData.Data (Lp ℝ 2 μ) Ω P) ↦
  WhiteCanonicalRestartFields.direct μ p heat β r dw c C hdw hc hC hr hr1 hl hu D₀ basis
local notation "DF" => fun (D₀ : IsonormalData.Data (Lp ℝ 2 μ) Ω P) ↦
  WhiteCanonicalRestartFields.directField μ p heat β r dw c C hdw hc hC hr hr1 hl hu D₀ basis
local notation "G" => fun (D₀ : IsonormalData.Data (Lp ℝ 2 μ) Ω P) ↦
  WhiteCanonicalRestartFields.initial μ p heat β r dw c C hdw hc hC hr hr1 hl hu D₀ basis

variable (b : ℝ≥0) (a B : ℝ) (ha : (b:ℝ) < a) (hB : a < B) (y : X)
local notation "D'" => IsonormalTimeTransport.data D (TemporalExtension.shift (b:ℝ) b.property)
local notation "ha'" => sub_pos.mpr ha
local notation "hB'" => sub_lt_sub_right hB (b:ℝ)

/-- Both interval fields have the same underlying original shifted field. -/
theorem field_eq :
    Z D b b.property = Z (D') 0 le_rfl := by
  unfold FundamentalWhiteInterval.field
  simp only [TemporalShiftComposition.shift_zero,TemporalShiftComposition.data_id]

/-- The actual original field reads as the relative field at the original elapsed time. -/
theorem direct_eq (t : ℝ) (ω : Ω) (z : X) :
    F D b a b.property ha y ((t,ω),z) =
      F (D') 0 (a-(b:ℝ)) le_rfl ha' y ((t-(b:ℝ),ω),z) := by
  by_cases ht : a < t
  · have ht' : a-(b:ℝ) < t-(b:ℝ) := sub_lt_sub_right ht _
    simp only [WhiteCanonicalRestartFields.direct,dite_eq_left ht,dite_eq_left ht',sub_zero,
      field_eq μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b]
  · have ht' : ¬ a-(b:ℝ) < t-(b:ℝ) := fun h ↦ ht (sub_lt_sub_iff_right _ |>.mp h)
    simp only [WhiteCanonicalRestartFields.direct,dite_eq_right ht,dite_eq_right ht']

/-- The actual restart profile has exactly the same sample-space realization. -/
theorem initial_eq :
    G D b a b.property ha y = G (D') 0 (a-(b:ℝ)) le_rfl ha' y := by
  funext q
  simp only [WhiteCanonicalRestartFields.initial,sub_zero,
    field_eq μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b]

/-- A true original relative restart identity gives the true absolute same-noise
mild identity with the very same sample and terminal scalar cutoff. -/
theorem solves_absolute
    (hRel : WhiteBoundedRestart.Solves μ p (D') basis β (a-(b:ℝ)) (B-(b:ℝ))
      (DF (D') 0 (a-(b:ℝ)) (B-(b:ℝ)) le_rfl ha' hB' y)
      (G (D') 0 (a-(b:ℝ)) le_rfl ha' y)) :
    WhiteBoundedRestart.Solves μ p D basis β a B (DF D b a B b.property ha hB y)
      (G D b a b.property ha y) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  intro T hT x
  have hBT : b ≤ T := NNReal.coe_le_coe.mp (ha.trans hT.1).le
  have hT' : ((T-b:ℝ≥0):ℝ) = (T:ℝ)-(b:ℝ) := NNReal.coe_sub hBT
  have hmem : ((T-b:ℝ≥0):ℝ) ∈ Ioc (a-(b:ℝ)) (B-(b:ℝ)) := by
    rw [hT']
    exact ⟨sub_lt_sub_right hT.1 _, sub_le_sub_right hT.2 _⟩
  obtain ⟨e',he',hw',hm⟩ := hRel (T-b) hmem x
  obtain ⟨e,he,hw⟩ := WhiteCanonicalRestartFields.exists_endpoint_term μ p heat r dw c C
    hc hC hr1 hu D basis b a B b.property ha (DF D b a B b.property ha hB y) T hT x
  refine ⟨e,he,hw,?_⟩
  let u := DF D b a B b.property ha hB y
  let v := DF (D') 0 (a-(b:ℝ)) (B-(b:ℝ)) le_rfl ha' hB' y
  have hzero : ∀ t ≤ (b:ℝ), ∀ ω z, u.value ((t,ω),z) = 0 :=
    fun t ht ↦ u.zero_before t (ht.trans ha.le)
  have hv : ∀ t ≥ (b:ℝ), ∀ ω z, u.value ((t,ω),z) = v.value ((t-(b:ℝ),ω),z) :=
    fun t _ ω z ↦ direct_eq μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b a ha y t ω z
  have hp := RestartWhitePhysicalLag.physical_eq μ D p b T hBT x e e' u.value v.value hzero hv he he' hw hw'
  have htar := RestartWhiteScalarLag.target_eq μ D b basis e e' hp
  have hi := RestartIntegralLag.integral_shift D b basis (WhiteScalarTerms.target basis e')
  rw [htar] at hi
  have hvI := (WhiteScalarTerms.value_ae basis e).symm.trans
    ((congrArg (fun q : Lp ℝ 2 P ↦ (q : Ω → ℝ)) hi).eventuallyEq.trans
      (WhiteScalarTerms.value_ae basis e'))
  have hs : ((T-b:ℝ≥0):ℝ) - (a-(b:ℝ)) = (T:ℝ)-a := by rw [hT']; ring
  have hg := initial_eq μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b a ha y
  filter_upwards [hm,hvI] with ω hM hI
  change u.value (((T:ℝ),ω),x) = _
  rw [hv T (ha.trans hT.1).le ω x,← hT']
  change v.value ((((T-b:ℝ≥0):ℝ),ω),x) =
    BoundedRestartField.heatInitial μ p (G D b a b.property ha y) a T x ω + β * WhiteScalarTerms.value basis e ω
  rw [hM,hI]
  simp only [BoundedRestartField.heatInitial,hs,hg]

end BCCK.WhiteRestartTranslation
