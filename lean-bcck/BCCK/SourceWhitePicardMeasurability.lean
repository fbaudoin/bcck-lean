module
public import BCCK.PicardMomentContinuity
public import BCCK.SourceWhiteMildIncrements

/-! # The actual real white Picard-moment supremum is measurable -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

namespace BCCK.SourceWhitePicardMeasurability

open PicardMomentContinuity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Nonempty X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (sdata : SourceHeatKernelProperties.SemigroupData μ p)
  (dh dw q c C : ℝ) (hdh : 0 < dh) (hdw : 0 < dw) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y, c*t^(-(dh/dw))*Real.exp (-(C*(dist x y^dw/t)^q)) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-(dh/dw))*Real.exp (-(c*(dist x y^dw/t)^q)))
  (hrec : dh < dw)
  (κ W : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "r" => dh/dw
local notation "ub" => SourceHeatAbsoluteTimeDifference.uniform_upper p r dw q c C hc hC hupper
local notation "ud" => fun t ht x ↦ (ub) t ht x x
local notation "hr'" => (div_lt_one hdw).mpr hrec
local notation "K" => WhiteSourceChaosSum.kernels μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (ud) hr' (le_of_lt hC) β u₀ h₀ hb
local notation "V" => WhiteSourceChaosSum.value μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (ud) hr' (le_of_lt hC) β u₀ h₀ hb D basis
local notation "U" => WhiteChaosConvolution.coefficient μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (ud) hr' (le_of_lt hC) β u₀ h₀ hb D basis
local notation "point" => Parameter (X := X)

include sdata hdh hdw hq hlower hκ hW hw in
omit [Nonempty X] in
/-- The original white canonical sum is continuous in (L²(Ω,P)) on positive parameters. -/
theorem continuous_value :
    Continuous (fun s : point ↦ V s.val.1 s.property s.val.2) := by
  have hr := (div_pos hdh hdw).le
  have hα : -1 < 2*(0:ℝ)-dh/dw := by linarith [(hr')]
  have hLt := (HolderSourceExponents.time_range 0 dw dh hdw hα (by simpa using div_pos hdh hdw)).1
  have hLx := (HolderSourceExponents.space_range 0 dw dh κ hdw hκ hα).1
  let θt := HolderSourceExponents.time 0 dw dh/2
  let θx := HolderSourceExponents.space 0 dw dh κ/2
  have ht : 0 < θt := half_pos hLt
  have hx : 0 < θx := half_pos hLx
  apply continuous_of_increment _ (θt*2) (θx*2) (by positivity) (by positivity)
  intro l b hl hlb
  obtain ⟨M,hM,hi⟩ := SourceWhiteMildIncrements.source_moment_le μ p heat sdata r dw q c C
    hr hr' hdw hq hc hC hlower hupper κ W hκ hW hw β u₀ h₀ hb D basis dh rfl
    l b hl hlb θt θx ht (half_lt_self hLt) hx (half_lt_self hLx) 2 le_rfl
  refine ⟨M,?_⟩
  intro s t hs ht'
  have he (v : point) :
      (fun ω ↦ U ((v.val.1,ω),v.val.2)) =ᵐ[P] V v.val.1 v.property v.val.2 :=
    WhiteChaosJointField.field_ae μ p heat.measurable heat.nonneg heat.mass heat.symmetric
      heat.chapman r C (ud) hr' (le_of_lt hC) β u₀ h₀ hb D basis v.val.1 v.property v.val.2
  rw [square_norm_sub (V s.val.1 s.property s.val.2) (V t.val.1 t.property t.val.2)
    _ _ (he s).symm (he t).symm]
  simpa only [Real.rpow_two] using (hi s.val t.val hs ht').2

include sdata hdh hdw hq hlower hκ hW hw in
/-- The literal supremum of the canonical white Picard moments is lower semicontinuous. -/
theorem lowerSemicontinuous_moment (n : ℕ) :
    LowerSemicontinuous (fun t : {t : ℝ // 0 < t} ↦ SourcePicardMomentSupremum.moment
      (fun x : X ↦ HilbertWienerTransport.integral D basis n (K t.val t.property x n))) := by
  apply lowerSemicontinuous_series D basis
    (fun s : point ↦ V s.val.1 s.property s.val.2)
    (continuous_value μ p heat sdata dh dw q c C hdh hdw hq hc hC hlower hupper hrec
      κ W hκ hW hw u₀ h₀ hb β D basis)
    (fun s : point ↦ K s.val.1 s.property s.val.2)
    (fun s ↦ WhiteSourceChaosSum.hasSum_value μ p heat.measurable heat.nonneg heat.mass
      heat.symmetric heat.chapman r C (ud) hr' (le_of_lt hC) β u₀ h₀ hb D basis s.val.1 s.property s.val.2)
  intro t
  exact ⟨_,fun x ↦ WhiteSourceChaosSum.norm_integral_sq_le μ p heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman r C (ud) hr' (le_of_lt hC) β u₀ h₀ hb D basis 1 one_pos t.val t.property x n⟩

include sdata hdh hdw hq hlower hκ hW hw in
/-- The literal real running moment supremum, extended by zero away from positive times. -/
theorem measurable_moment (n : ℕ) :
    Measurable (fun t : ℝ ↦ if ht : 0 < t then SourcePicardMomentSupremum.moment
      (fun x : X ↦ HilbertWienerTransport.integral D basis n (K t ht x n)) else 0) :=
  Measurable.dite ((lowerSemicontinuous_moment μ p heat sdata dh dw q c C hdh hdw hq hc hC
    hlower hupper hrec κ W hκ hW hw u₀ h₀ hb β D basis n).measurable)
      measurable_const measurableSet_Ioi

end BCCK.SourceWhitePicardMeasurability
