module
public import BCCK.SourceStructuralWeakBakryEmery
public import BCCK.SourceWhiteHolder
public import BCCK.SourceColoredHolder
public import BCCK.SourceHeatGeneratorIdentification
public import BCCK.Parameters

/-! # Actual canonical Hölder modifications at the derived structural exponent

The exponent comes from the original given heat, generator and process components.
The output uses the same probability space and literal canonical scalar fields.
Caller-supplied sharper exponents retain the separate SourceWhiteHolder and
SourceColoredHolder interfaces. No weak Bakry–Émery premise is added here.
-/
@[expose] public section
open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceStructuralHolder

section Outputs
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]

/-- Literal deterministic increment moments on every positive source time window. -/
def MomentControl (ν : Measure Ω) (F : (ℝ × X) × Ω → ℝ) (α dw dh κ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∀ θt θx : ℝ,
    0 < θt → θt < HolderSourceExponents.time α dw dh →
    0 < θx → θx < HolderSourceExponents.space α dw dh κ → ∀ m : ℝ, 2 ≤ m →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ × X, s.1 ∈ Icc a b → t.1 ∈ Icc a b →
      Integrable (fun ω ↦ |F (s,ω)-F (t,ω)| ^ m) ν ∧
      (∫ ω, |F (s,ω)-F (t,ω)| ^ m ∂ν) ≤
        K*(|s.1-t.1| ^ (θt*m)+dist s.2 t.2^(θx*m))

/-- One jointly measurable original-space modification with every strict local order. -/
def Modification (ν : Measure Ω) (F : (ℝ × X) × Ω → ℝ) (α dw dh κ : ℝ) : Prop :=
  ∃ V : HolderExhaustion.Domain X → Ω → ℝ,
    Measurable (Function.uncurry V) ∧
    (∀ z, V z =ᵐ[ν] (fun ω ↦ F (((z.1:ℝ),z.2),ω))) ∧
    ∀ᵐ ω ∂ν, Continuous (fun z ↦ V z ω) ∧
      ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ,
        0 < δt → δt < HolderSourceExponents.time α dw dh →
        0 < δx → δx < HolderSourceExponents.space α dw dh κ →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain X,
          a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b → dist s.2 x₀ ≤ R →
          a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
          |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)| ^ δt+dist s.2 t.2^δx)
end Outputs

variable {X A Ω : Type*} [MetricSpace X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hdh : 0 < dh) (hdw : 2 ≤ dw)
  (hcμ : 0 < cμ) (hCμ : 0 < Cμ)
  (hlower : ∀ x : X, ∀ R > 0,
    ENNReal.ofReal (cμ*R^dh) ≤ μ (ball x R))
  (hupper : ∀ x : X, ∀ R > 0,
    μ (ball x R) ≤ ENNReal.ofReal (Cμ*R^dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c*t^(-dh/dw)*
    Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-dh/dw)*
    Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mA) (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingConditional P ℱ B)
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (hpath : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω))
  {ν : Measure Ω} [ν.IsComplete] {ι : Type*}

local notation "k" => PositiveTimeHeat.zeroExtend p
local notation "Σμ" => AhlforsMeasure.sigmaFinite o dh Cμ hupper
local notation "SC" => AhlforsSeparability.secondCountable_of_ahlfors
  o dh cμ Cμ hcμ hlower hupper
local notation "trans" => SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
local notation "heat" => SourceHeatKernelProperties.of_source_components μ o dh dw cμ Cμ hcμ
  hlower hupper p hp c C hc hC hl hu s trans
local notation "s0" => SourceHeatGeneratorIdentification.zeroExtendData μ p s
local notation "hdw0" => zero_lt_two.trans_le hdw
local notation "hq0" => div_pos zero_lt_one (sub_pos.mpr (one_lt_two.trans_le hdw))
local notation "hl0" => (fun t ht x y ↦ by
  simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht, neg_div] using hl t ht x y)
local notation "hu0" => (fun t ht x y ↦ by
  simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht, neg_div] using hu t ht x y)
local notation "ub" => SourceHeatAbsoluteTimeDifference.uniform_upper
  k (dh/dw) dw (1/(dw-1)) c C hc hC hu0

include hdh hdw hCμ hadapt hpath in
/-- A structural exponent precedes all couplings, bounded data and original white noise data. -/
theorem white (hrec : dh < dw) :
    letI : SigmaFinite μ := Σμ
    letI : SecondCountableTopology X := SC
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
        (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
        (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)),
      let F := WhiteChaosJointField.field μ k (heat).measurable (heat).nonneg (heat).mass
        (heat).symmetric (heat).chapman (dh/dw) C (fun t ht x ↦ ub t ht x x)
        ((div_lt_one hdw0).mpr hrec) hC.le β u₀ h₀ hb D basis
      MomentControl ν F 0 dw dh κ ∧ Modification ν F 0 dw dh κ := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  obtain ⟨κ,W,hκ,hκ1,hW,hw⟩ := SourceStructuralWeakBakryEmery.estimate μ o dh dw cμ Cμ
    hcμ hCμ hlower hupper p hp c C hc hC hl hu s P ℱ B hB hadapt hsmp hlaw hpath hdh hdw
  have hw0 : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W := by
    intro t ht f hf x y
    simpa only [HeatSpatialSmoothing.average, PositiveTimeHeat.zeroExtend_of_pos p ht] using
      hw t ht f hf x y
  refine ⟨κ,hκ,hκ1,?_⟩
  intro β u₀ h₀ hb D basis
  constructor
  · simpa only [MomentControl, WhiteChaosConvolution.coefficient] using
      (SourceWhiteMildIncrements.source_moment_le μ k heat s0 (dh/dw) dw (1/(dw-1)) c C
        (div_pos hdh hdw0).le ((div_lt_one hdw0).mpr hrec) hdw0 hq0 hc hC hl0 hu0
        κ W hκ hW hw0 β u₀ h₀ hb D basis dh rfl)
  · simpa only [Modification, WhiteChaosConvolution.coefficient] using
      (SourceWhiteHolder.exists_modification μ o dh dw cμ Cμ hdh hdw0 hrec hcμ hlower hupper
        k heat s0 (1/(dw-1)) c C hq0 hc hC hl0 hu0 κ W hκ hκ1.le hW hw0
        β u₀ h₀ hb D basis)

include hdh hdw hCμ hadapt hpath in
/-- The structural exponent also precedes every admissible positive covariance order. -/
theorem colored :
    letI : SigmaFinite μ := Σμ
    letI : SecondCountableTopology X := SC
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ (γ : ℝ) (hγ : 0 < γ) (hAdm : Parameters.Admissible dh dw γ)
        (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
        (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ k (heat).measurable) Ω ν)
        (basis : HilbertBasis ι ℝ
          (TemporalNoise.Space (RieszSobolev.Sobolev μ γ k (heat).measurable))),
      let hr := (Parameters.admissible_iff hdw0).mp hAdm
      let F := ColoredChaosJointField.field μ k heat (dh/dw) C ub γ hγ hr.2.1 hC.le
        (sub_pos.mpr hr.2.2) u₀ h₀ hb β D basis
      MomentControl ν F γ dw dh κ ∧ Modification ν F γ dw dh κ := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  obtain ⟨κ,W,hκ,hκ1,hW,hw⟩ := SourceStructuralWeakBakryEmery.estimate μ o dh dw cμ Cμ
    hcμ hCμ hlower hupper p hp c C hc hC hl hu s P ℱ B hB hadapt hsmp hlaw hpath hdh hdw
  have hw0 : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W := by
    intro t ht f hf x y
    simpa only [HeatSpatialSmoothing.average, PositiveTimeHeat.zeroExtend_of_pos p ht] using
      hw t ht f hf x y
  refine ⟨κ,hκ,hκ1,?_⟩
  intro γ hγ hAdm β u₀ h₀ hb D basis
  have hr := (Parameters.admissible_iff hdw0).mp hAdm
  constructor
  · simpa only [MomentControl, ColoredChaosConvolution.coefficient] using
      (SourceColoredMildIncrements.source_moment_le μ k heat s0 (dh/dw) dw (1/(dw-1)) c C
        (div_pos hdh hdw0).le hdw0 hq0 hc hC hl0 hu0 γ hγ hr.2.1 (sub_pos.mpr hr.2.2)
        κ W hκ hW hw0 u₀ h₀ hb β D basis dh rfl)
  · simpa only [Modification, ColoredChaosConvolution.coefficient] using
      (SourceColoredHolder.exists_modification μ o dh dw cμ Cμ hdh hdw0 hcμ hlower hupper
        k heat s0 (1/(dw-1)) c C hq0 hc hC hl0 hu0 γ hγ hr.2.1 (sub_pos.mpr hr.2.2)
        κ W hκ hκ1.le hW hw0 β u₀ h₀ hb D basis)

end BCCK.SourceStructuralHolder
