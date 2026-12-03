module
public import BCCK.AhlforsProper
public import BCCK.SourceHolderAssembly
public import BCCK.SourceWhiteMildIncrements

/-! # A jointly continuous original white PAM modification with all strict source orders -/
@[expose] public section
open MeasureTheory Filter Metric
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.SourceWhiteHolder

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SigmaFinite μ] [SecondCountableTopology X] (o : X)
  (dh dw cμ Cμ : ℝ) (hdh : 0 < dh) (hdw : 0 < dw) (hrec : dh < dw) (hcμ : 0 < cμ)
  (hμl : ∀ x R, 0 < R → ENNReal.ofReal (cμ*R^dh) ≤ μ (ball x R))
  (hμu : ∀ x R, 0 < R → μ (ball x R) ≤ ENNReal.ofReal (Cμ*R^dh))
  (k : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ k)
  (sdata : SourceHeatKernelProperties.SemigroupData μ k)
  (q c C : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x z, c*t^(-(dh/dw))*Real.exp (-(C*(dist x z^dw/t)^q)) ≤ k t x z)
  (hu : ∀ t > 0, ∀ x z, k t x z ≤ C*t^(-(dh/dw))*Real.exp (-(c*(dist x z^dw/t)^q)))
  (κ W : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hW : 0 < W)
  (hw : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W)
  (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "hdiag" => (fun t ht x ↦
  SourceHeatAbsoluteTimeDifference.uniform_upper k (dh/dw) dw q c C hc hC hu t ht x x)
local notation "U" => WhiteChaosConvolution.coefficient μ k heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman (dh/dw) C hdiag ((div_lt_one hdw).mpr hrec) hC.le β u₀ h₀ hb D basis
local notation "Lt" => HolderSourceExponents.time 0 dw dh
local notation "Lx" => HolderSourceExponents.space 0 dw dh κ

include o sdata hdh hcμ hμl hμu hq hl hκ hκ1 hW hw in
/-- The common-event Hölder modification of the actual original white mild solution. -/
theorem exists_modification :
    ∃ V : HolderExhaustion.Domain X → Ω → ℝ,
      Measurable (Function.uncurry V) ∧ (∀ s, V s =ᵐ[P] (fun ω ↦ U (((s.1:ℝ),ω),s.2))) ∧
      ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ, 0 < δt → δt < Lt → 0 < δx → δx < Lx →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain X, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
            dist s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)| ^ δt + dist s.2 t.2^δx) := by
  have : ProperSpace X := AhlforsProper.properSpace μ dh cμ Cμ hcμ hμl hμu
  have hr := div_pos hdh hdw
  have hr1 := (div_lt_one hdw).mpr hrec
  have hα : -1 < 2*(0:ℝ)-dh/dw := by linarith
  have hα' : 2*(0:ℝ) < dh/dw := by simpa using hr
  obtain ⟨hLt,hLt1⟩ := HolderSourceExponents.time_range 0 dw dh hdw hα hα'
  obtain ⟨hLx,hLxκ⟩ := HolderSourceExponents.space_range 0 dw dh κ hdw hκ hα
  have hU := WhiteChaosConvolution.measurable_U μ k heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman (dh/dw) C hdiag hr1 hC.le β u₀ h₀ hb D basis
  exact SourceHolderAssembly.exists_modification μ dh cμ Cμ hdh hcμ hμl hμu o
    (fun _ ↦ isCompact_closedBall _ _) (fun z ω ↦ U ((z.1,ω),z.2))
    (fun z ↦ hU.comp (by fun_prop)) Lt Lx hLt hLt1.le hLx (hLxκ.trans hκ1)
    (SourceWhiteMildIncrements.source_moment_le μ k heat sdata (dh/dw) dw q c C
      hr.le hr1 hdw hq hc hC hl hu κ W hκ hW hw β u₀ h₀ hb D basis dh rfl)

end BCCK.SourceWhiteHolder
