module
public import BCCK.AhlforsProper
public import BCCK.SourceHolderAssembly
public import BCCK.SourceColoredMildIncrements

/-! # The original positive-order solution has all strict source Hölder orders

Sigma-finiteness, second countability and properness are derived from the original Ahlfors
bounds and completeness. The result concerns a modification on the same sample space, on the
paper's strictly positive time domain. It does not assert arbitrary-competitor uniqueness.
-/
@[expose] public section
open MeasureTheory Filter Metric
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace BCCK.SourceColoredHolder

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (o : X)
  (dh dw cμ Cμ : ℝ) (hdh : 0 < dh) (hdw : 0 < dw) (hcμ : 0 < cμ)
  (hμl : ∀ x R, 0 < R → ENNReal.ofReal (cμ*R^dh) ≤ μ (ball x R))
  (hμu : ∀ x R, 0 < R → μ (ball x R) ≤ ENNReal.ofReal (Cμ*R^dh))

variable (k : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ k)
  (sdata : SourceHeatKernelProperties.SemigroupData μ k)
  (q c C : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x z, c*t^(-(dh/dw))*Real.exp (-(C*(dist x z^dw/t)^q)) ≤ k t x z)
  (hu : ∀ t > 0, ∀ x z, k t x z ≤ C*t^(-(dh/dw))*Real.exp (-(c*(dist x z^dw/t)^q)))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < dh/dw) (hD : 0 < 1+2*γ-dh/dw)
  (κ W : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hW : 0 < W)
  (hw : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W)
  (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  {ι : Type*}

local notation "ub" =>
  SourceHeatAbsoluteTimeDifference.uniform_upper k (dh/dw) dw q c C hc hC hu
local notation "Lt" => HolderSourceExponents.time γ dw dh
local notation "Lx" => HolderSourceExponents.space γ dw dh κ

include o sdata hdh hdw hcμ hμl hμu hq hl hκ hκ1 hW hw in
/-- The common-event Hölder modification of the actual original colored mild solution. -/
theorem exists_modification :
    letI : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ hμu
    let : SecondCountableTopology X :=
      AhlforsSeparability.secondCountable_of_ahlfors (μ := μ) o dh cμ Cμ hcμ hμl hμu
    ∀ (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ k heat.measurable) Ω P)
      (basis : HilbertBasis ι ℝ
        (TemporalNoise.Space (RieszSobolev.Sobolev μ γ k heat.measurable))),
    ∃ V : HolderExhaustion.Domain X → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      (∀ s, V s =ᵐ[P] (fun ω ↦ (ColoredChaosConvolution.coefficient
        μ k heat (dh/dw) C ub γ hγ hγr
        hC.le hD u₀ h₀ hb β D basis) (((s.1:ℝ),ω),s.2))) ∧
      ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ, 0 < δt → δt < Lt → 0 < δx → δx < Lx →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain X, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
            dist s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)| ^ δt + dist s.2 t.2^δx) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ hμu
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors (μ := μ) o dh cμ Cμ hcμ hμl hμu
  dsimp only
  intro D basis
  have : ProperSpace X := AhlforsProper.properSpace μ dh cμ Cμ hcμ hμl hμu
  have hr := div_pos hdh hdw
  have hα : -1 < 2*γ-dh/dw := by linarith
  obtain ⟨hLt,hLt1⟩ := HolderSourceExponents.time_range γ dw dh hdw hα hγr
  obtain ⟨hLx,hLxκ⟩ := HolderSourceExponents.space_range γ dw dh κ hdw hκ hα
  have hU := ColoredChaosConvolution.measurable_coefficient μ k heat (dh/dw) C ub γ hγ hγr
    hC.le hD u₀ h₀ hb β D basis
  exact SourceHolderAssembly.exists_modification μ dh cμ Cμ hdh hcμ hμl hμu o
    (fun _ ↦ isCompact_closedBall _ _)
    (fun z ω ↦ (ColoredChaosConvolution.coefficient μ k heat (dh/dw) C ub γ hγ hγr
        hC.le hD u₀ h₀ hb β D basis) ((z.1,ω),z.2))
    (fun z ↦ hU.comp (by fun_prop)) Lt Lx hLt hLt1.le hLx (hLxκ.trans hκ1)
    (SourceColoredMildIncrements.source_moment_le μ k heat sdata (dh/dw) dw q c C
      hr.le hdw hq hc hC hl hu γ hγ hγr hD κ W hκ hW hw u₀ h₀ hb β D basis dh rfl)

end BCCK.SourceColoredHolder
