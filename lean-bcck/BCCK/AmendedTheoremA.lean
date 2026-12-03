module
public import BCCK.ColoredBoundedUniqueness
public import BCCK.RieszWickNonneg
public import BCCK.RieszWickPos
public import BCCK.WhiteWickNonneg
public import BCCK.WhiteWickPos
public import BCCK.WhiteMildWellposedness

/-! # Theorem A in the amended mild class

Revised manuscript of 2026-12-02 (`paper-revised/bcck-formalization-revision.tex`): Definition
`def:mild-PAM-solution` carries the moment condition
`sup_{(t,x) ∈ (0,T] × X} E[u(t,x)^2] < ∞` for every `T`.

Positive order: every solution in this class is almost surely the original chaos
sum at each positive-time point, satisfies the displayed geometric second-moment
bound, is nonnegative for nonnegative data and strictly positive for nonzero
nonnegative data. White noise: the moment condition holds for every original mild
solution, so the amended and original classes coincide, and the same conclusions hold.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace BCCK.AmendedTheoremA.Colored
variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (sd : SourceHeatKernelProperties.SemigroupData μ p)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hD : 0 < 1 + 2 * γ - r)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  (β : ℝ) (hβ : 0 ≤ β) (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (hstart : ∀ᵐ a ∂P x, B 0 a = x)
  {ν : Measure Ω} [ν.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))
  (hpos : ∀ t > 0, ∀ x y, 0 < p t x y) (hne : ¬ u₀ =ᵐ[μ] 0)
  (s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
  (hs : ColoredBoundedUniqueness.Bounded μ p k γ u₀ β D basis s)

local notation "V" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis (T : ℝ) hT x

include hs in
/-- Every solution in the amended class is the original chaos sum almost surely. -/
theorem ae_eq_chaos : (fun ω ↦ s.value ((T,x),ω)) =ᵐ[ν] (V : Ω → ℝ) := by
  have h1 := ColoredBoundedUniqueness.unique μ p k r C hu γ hγ hγr hC u₀ β D basis s
    (ColoredCompetitorConstruction.constructed μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis)
    hs (ColoredBoundedUniqueness.constructed_bounded μ p k r C hu γ hγ hγr hC u₀ β D basis
      hD h₀ hb) T x
  have h2 : (fun ω ↦ (ColoredCompetitorConstruction.constructed μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis).value ((T,x),ω)) =ᵐ[ν] (V : Ω → ℝ) :=
    ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis (T : ℝ) hT x
  exact h1.trans h2

include hC hu hγ hγr hD h₀ hb hT hs in
/-- The displayed geometric second-moment bound holds for every solution in the class. -/
theorem integral_sq_le (ρ : ℝ) (hρ : 0 < ρ)
    (hκ : ColoredHeatChainEnergy.lagConstant γ r C ρ β < 1) :
    ∫ ω, s.value ((T,x),ω) ^ 2 ∂ν ≤ (lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * T) *
      ∑' j : ℕ, (ColoredHeatChainEnergy.lagConstant γ r C ρ β) ^ j := by
  letI : IsProbabilityMeasure ν := D.gaussian.isProbabilityMeasure
  calc ∫ ω, s.value ((T,x),ω) ^ 2 ∂ν = ‖V‖ ^ 2 :=
        ColoredBoundedUniqueness.integral_sq_eq_norm_sq _ _
          (ae_eq_chaos μ p k r C hC hu γ hγ hγr hD u₀ h₀ hb β T hT x D basis s hs)
    _ ≤ _ := ColoredSourceChaosSum.norm_value_sq_le μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
        D basis ρ hρ hκ (T : ℝ) hT x

include hp sd hC hu hγ hγr hD hB hlaw hadapt hsmp h₀ hb h₀n hβ hT hstart hs in
/-- Nonnegative data: every solution in the class is almost surely nonnegative. -/
theorem ae_nonneg : ∀ᵐ ω ∂ν, 0 ≤ s.value ((T,x),ω) := by
  have h := RieszWickNonneg.chaos_ae_nonneg μ p k hp sd r C hC hu γ hγ hγr hD
    P B hB hlaw ℱ hadapt hsmp u₀ h₀ hb h₀n β hβ T hT x hstart D basis
  filter_upwards [h, ae_eq_chaos μ p k r C hC hu γ hγ hγr hD u₀ h₀ hb β T hT x D basis s hs]
    with ω h1 h2
  have h2' : s.value ((T,x),ω) = (V : Ω → ℝ) ω := h2
  have h1' : (0 : ℝ) ≤ (V : Ω → ℝ) ω := h1
  exact le_of_le_of_eq h1' h2'.symm

include hp sd hC hu hγ hγr hD hB hlaw hadapt hsmp h₀ hb h₀n hβ hT hstart hpos hne hs in
/-- Nonzero nonnegative data: every solution in the class is almost surely positive. -/
theorem ae_pos : ∀ᵐ ω ∂ν, 0 < s.value ((T,x),ω) := by
  have h := RieszWickPos.chaos_ae_pos μ p k hp sd r C hC hu γ hγ hγr hD
    P B hB hlaw ℱ hadapt hsmp u₀ h₀ hb h₀n β hβ T hT x hstart D basis hpos hne
  filter_upwards [h, ae_eq_chaos μ p k r C hC hu γ hγ hγr hD u₀ h₀ hb β T hT x D basis s hs]
    with ω h1 h2
  have h2' : s.value ((T,x),ω) = (V : Ω → ℝ) ω := h2
  have h1' : (0 : ℝ) < (V : Ω → ℝ) ω := h1
  exact lt_of_lt_of_eq h1' h2'.symm

end BCCK.AmendedTheoremA.Colored

namespace BCCK.AmendedTheoremA.White
variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (sd : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) (hstart : ∀ᵐ ω ∂P x, B 0 ω = x)
  (hpos : ∀ t > 0, ∀ x y, 0 < p t x y) (hne : ¬ u₀ =ᵐ[μ] 0)
  (s : WhiteMildCompetitor.Solution μ p k.measurable D basis u₀ β)

local notation "d" => fun t ht x ↦ hu t ht x x
local notation "V" => WhiteSourceChaosSum.value μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb D basis (T : ℝ) hT x

/-- Every original white mild solution is the original chaos sum almost surely. -/
theorem ae_eq_chaos : (fun ω ↦ s.value ((T,x),ω)) =ᵐ[ν] (V : Ω → ℝ) :=
  (WhiteMildChaosCoefficients.field_ae μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
      r C d hr hC β u₀ h₀ hb D basis s T hT x).trans
    (WhiteChaosJointField.field_ae μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
      r C d hr hC β u₀ h₀ hb D basis (T : ℝ) hT x)

include hu hr hC h₀ hb in
/-- At order zero the moment condition of the amended class holds for every original
mild solution. -/
theorem bounded (T' : ℝ≥0) : ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T' → ∀ y : X,
    ∫ ω, s.value ((t,y),ω) ^ 2 ∂ν ≤ M := by
  letI : IsProbabilityMeasure ν := D.gaussian.isProbabilityMeasure
  obtain ⟨ρ, hρ1, hκ⟩ := WhiteHeatDamping.exists_damping r C β 1 hr one_pos
  have hρ : 0 < ρ := by linarith
  have hκ₀ : 0 ≤ β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ :=
    mul_nonneg (sq_nonneg β) (WhiteHeatChainEnergy.lagConstant_nonneg r C ρ hr hC hρ)
  refine ⟨(lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * T') *
    ∑' j : ℕ, (β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ) ^ j, ?_⟩
  intro t ht htT y
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  calc ∫ ω, s.value ((t,y),ω) ^ 2 ∂ν
      = ‖WhiteSourceChaosSum.value μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
          r C d hr hC β u₀ h₀ hb D basis (t : ℝ) htr y‖ ^ 2 :=
        ColoredBoundedUniqueness.integral_sq_eq_norm_sq _ _
          (ae_eq_chaos μ p k r C hu hr hC β u₀ h₀ hb D basis t htr y s)
    _ ≤ (lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t) *
          ∑' j : ℕ, (β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ) ^ j :=
        WhiteSourceChaosSum.norm_value_sq_le μ p k.measurable k.nonneg k.mass k.symmetric
          k.chapman r C d hr hC β u₀ h₀ hb D basis ρ hρ hκ (t : ℝ) htr y
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun j ↦ pow_nonneg hκ₀ j)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (by exact_mod_cast htT) hρ.le)

include hu hr hC h₀ hb in
/-- Existence and uniqueness at order zero, in the amended class. -/
theorem exists_unique_amended :
    ∃ s : WhiteMildCompetitor.Solution μ p k.measurable D basis u₀ β,
      (∀ T' : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T' → ∀ y : X,
        ∫ ω, s.value ((t,y),ω) ^ 2 ∂ν ≤ M) ∧
      ∀ v : WhiteMildCompetitor.Solution μ p k.measurable D basis u₀ β,
        ∀ (t : ℝ≥0) (y : X),
          (fun ω ↦ v.value ((t,y),ω)) =ᵐ[ν] (fun ω ↦ s.value ((t,y),ω)) := by
  obtain ⟨s, -, hs⟩ := WhiteMildWellposedness.exists_ae_unique μ p k.measurable k.nonneg
    k.mass k.symmetric k.chapman r C d hr hC β u₀ h₀ hb D basis
  exact ⟨s, bounded μ p k r C hu hr hC β u₀ h₀ hb D basis s, fun v t y ↦ (hs v t y).symm⟩

include sd hB hp hlaw hadapt hsmp hu hr hC h₀ hb h₀n hT hstart in
/-- Nonnegative data: every original white mild solution is almost surely nonnegative. -/
theorem ae_nonneg : ∀ᵐ ω ∂ν, 0 ≤ s.value ((T,x),ω) := by
  have h := WhiteWickNonneg.chaos_ae_nonneg μ p k sd P B hB hp hlaw ℱ hadapt hsmp
    r C hu hr hC β u₀ h₀ hb h₀n D basis T hT x hstart
  filter_upwards [h, ae_eq_chaos μ p k r C hu hr hC β u₀ h₀ hb D basis T hT x s] with ω h1 h2
  have h2' : s.value ((T,x),ω) = (V : Ω → ℝ) ω := h2
  have h1' : (0 : ℝ) ≤ (V : Ω → ℝ) ω := h1
  exact le_of_le_of_eq h1' h2'.symm

include sd hB hp hlaw hadapt hsmp hu hr hC h₀ hb h₀n hT hstart hpos hne in
/-- Nonzero nonnegative data: every original white mild solution is almost surely positive. -/
theorem ae_pos : ∀ᵐ ω ∂ν, 0 < s.value ((T,x),ω) := by
  have h := WhiteWickPos.chaos_ae_pos μ p k sd P B hB hp hlaw ℱ hadapt hsmp
    r C hu hr hC β u₀ h₀ hb h₀n D basis T hT x hstart hpos hne
  filter_upwards [h, ae_eq_chaos μ p k r C hu hr hC β u₀ h₀ hb D basis T hT x s] with ω h1 h2
  have h2' : s.value ((T,x),ω) = (V : Ω → ℝ) ω := h2
  have h1' : (0 : ℝ) < (V : Ω → ℝ) ω := h1
  exact lt_of_lt_of_eq h1' h2'.symm

end BCCK.AmendedTheoremA.White
