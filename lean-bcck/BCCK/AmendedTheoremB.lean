module
public import BCCK.AmendedTheoremA
public import BCCK.SourceColoredHolder
public import BCCK.SourceWhiteHolder

/-! # Theorem B in the amended class

Under the source assumptions (Ahlfors regularity, two-sided sub-Gaussian bounds, `wBE(κ)`),
every solution in the class of the revised Definition `def:mild-PAM-solution` admits one
jointly continuous modification on `(0,∞) × X` which, on every cylinder
`[a,b] × closedBall x₀ R`, is Hölder of every order `δt < ((1+2α)d_w-d_h)/(2d_w)` in time
and `δx < min(κ, ((1+2α)d_w-d_h)/2)` in space. The modification is the one already constructed
for the chaos solution; the identification of Theorem A transfers it.
-/

@[expose] public section
open MeasureTheory Filter Metric
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace BCCK.AmendedTheoremB.Colored
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (o : X)
  (dh dw cμ Cμ : ℝ) (hdh : 0 < dh) (hdw : 0 < dw) (hcμ : 0 < cμ)
  (hμl : ∀ x R, 0 < R → ENNReal.ofReal (cμ*R^dh) ≤ μ (ball x R))
  (hμu : ∀ x R, 0 < R → μ (ball x R) ≤ ENNReal.ofReal (Cμ*R^dh))
  (k : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ k)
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
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ k heat.measurable) Ω P)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ k heat.measurable)))

local notation "ub" =>
  SourceHeatAbsoluteTimeDifference.uniform_upper k (dh/dw) dw q c C hc hC hu
local notation "Lt" => HolderSourceExponents.time γ dw dh
local notation "Lx" => HolderSourceExponents.space γ dw dh κ

/-- A positive real time as a nonnegative time. -/
def toNN (z : HolderExhaustion.Domain X) : ℝ≥0 := ⟨(z.1 : ℝ), z.1.2.le⟩

include o sdata hdh hdw hcμ hμl hμu hq hc hC hl hu hγ hγr hD hκ hκ1 hW hw h₀ hb in
/-- **Theorem B, positive order.** Every solution in the amended class has one jointly
continuous modification with all strict source Hölder orders. -/
theorem holder_modification
    (s : ColoredMildCompetitor.Solution μ k heat.measurable γ D basis u₀ β)
    (hs : ColoredBoundedUniqueness.Bounded μ k heat γ u₀ β D basis s) :
    ∃ V : HolderExhaustion.Domain X → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      (∀ z, V z =ᵐ[P] (fun ω ↦ s.value ((toNN z, z.2), ω))) ∧
      ∀ᵐ ω ∂P, Continuous (fun z ↦ V z ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ, 0 < δt → δt < Lt → 0 < δx → δx < Lx →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain X, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
            dist s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)| ^ δt + dist s.2 t.2^δx) := by
  obtain ⟨V, hm, hae, hc⟩ := SourceColoredHolder.exists_modification μ o dh dw cμ Cμ hdh hdw
    hcμ hμl hμu k heat sdata q c C hq hc hC hl hu γ hγ hγr hD κ W hκ hκ1 hW hw β u₀ h₀ hb
    D basis
  refine ⟨V, hm, fun z ↦ ?_, hc⟩
  have h1 := ColoredChaosConvolution.coefficient_ae μ k heat (dh/dw) C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis (z.1 : ℝ) z.1.2 z.2
  have h2 := AmendedTheoremA.Colored.ae_eq_chaos μ k heat (dh/dw) C hC.le ub γ hγ hγr hD
    u₀ h₀ hb β (toNN z) z.1.2 z.2 D basis s hs
  exact (hae z).trans (h1.trans h2.symm)

end BCCK.AmendedTheoremB.Colored

namespace BCCK.AmendedTheoremB.White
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

local notation "ub" =>
  SourceHeatAbsoluteTimeDifference.uniform_upper k (dh/dw) dw q c C hc hC hu
local notation "Lt" => HolderSourceExponents.time 0 dw dh
local notation "Lx" => HolderSourceExponents.space 0 dw dh κ

include o sdata hdh hdw hrec hcμ hμl hμu hq hc hC hl hu hκ hκ1 hW hw h₀ hb in
/-- **Theorem B, order zero.** Every original white mild solution has one jointly
continuous modification with all strict source Hölder orders. -/
theorem holder_modification
    (s : WhiteMildCompetitor.Solution μ k heat.measurable D basis u₀ β) :
    ∃ V : HolderExhaustion.Domain X → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      (∀ z, V z =ᵐ[P] (fun ω ↦ s.value ((Colored.toNN z, z.2), ω))) ∧
      ∀ᵐ ω ∂P, Continuous (fun z ↦ V z ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ, 0 < δt → δt < Lt → 0 < δx → δx < Lx →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain X, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
            dist s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)| ^ δt + dist s.2 t.2^δx) := by
  obtain ⟨V, hm, hae, hc⟩ := SourceWhiteHolder.exists_modification μ o dh dw cμ Cμ hdh hdw hrec
    hcμ hμl hμu k heat sdata q c C hq hc hC hl hu κ W hκ hκ1 hW hw β u₀ h₀ hb D basis
  refine ⟨V, hm, fun z ↦ ?_, hc⟩
  have h1 := WhiteChaosJointField.field_ae μ k heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman (dh/dw) C (fun t ht x ↦ ub t ht x x) ((div_lt_one hdw).mpr hrec)
    hC.le β u₀ h₀ hb D basis (z.1 : ℝ) z.1.2 z.2
  have h2 := AmendedTheoremA.White.ae_eq_chaos μ k heat (dh/dw) C ub
    ((div_lt_one hdw).mpr hrec) hC.le β u₀ h₀ hb D basis (Colored.toNN z) z.1.2 z.2 s
  exact (hae z).trans (h1.trans h2.symm)

end BCCK.AmendedTheoremB.White
