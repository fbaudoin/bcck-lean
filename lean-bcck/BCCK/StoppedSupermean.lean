module
public import BCCK.KilledSupermean

/-! A true survival/strict-exit/horizon split gives the signed supermean comparisons.
The horizon event is retained and bounded, never declared null. The strict-exit
identity is an explicit interface for the already proved stopped Markov comparison. -/
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.StoppedSupermean

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- An actual strict-exit comparison and boundary bounds imply the survival supermean.
Here S is survival, A is strict exit, and Sᶜ\A is the retained exit-at-horizon event. -/
theorem comparison (S A : Set Ω) (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hAS : A ⊆ Sᶜ) (F G : Ω → ℝ) (hi : Integrable F P)
    (hGi : IntegrableOn G A P) (hstrict : (∫ ω in A, F ω ∂P) = ∫ ω in A, G ω ∂P)
    (m M : ℝ) (hglo : ∀ᵐ ω ∂P.restrict A, m ≤ G ω)
    (hghi : ∀ᵐ ω ∂P.restrict A, G ω ≤ M)
    (hflo : ∀ᵐ ω ∂P.restrict (Sᶜ\A), m ≤ F ω)
    (hfhi : ∀ᵐ ω ∂P.restrict (Sᶜ\A), F ω ≤ M) :
    (∫ ω in S, F ω - m ∂P) ≤ (∫ ω, F ω ∂P) - m ∧
      (∫ ω in S, M - F ω ∂P) ≤ M - ∫ ω, F ω ∂P := by
  let E := Sᶜ\A
  have hE : MeasurableSet E := hS.compl.diff hA
  have hdis : Disjoint A E := by
    apply Set.disjoint_left.mpr
    intro ω hω hωE
    exact hωE.2 hω
  have hunion : A ∪ E = Sᶜ := by
    dsimp only [E]
    exact union_sdiff_cancel hAS
  have hcut : (∫ ω in Sᶜ, F ω ∂P) =
      (∫ ω in A, G ω ∂P) + ∫ ω in E, F ω ∂P := by
    rw [← hunion, setIntegral_union hdis hE hi.integrableOn hi.integrableOn, hstrict]
  have hmass : P.real Sᶜ = P.real A + P.real E := by
    rw [← hunion]
    exact measureReal_union hdis hE
  have hG := KilledSupermean.boundary_bounds (P.restrict A) G hGi m M hglo hghi
  have hF := KilledSupermean.boundary_bounds (P.restrict E) F hi.integrableOn m M hflo hfhi
  rw [measureReal_restrict_apply_univ] at hG hF
  have hb : m * P.real Sᶜ ≤ (∫ ω in Sᶜ, F ω ∂P) ∧
      (∫ ω in Sᶜ, F ω ∂P) ≤ M * P.real Sᶜ := by
    rw [hcut, hmass]
    constructor <;> nlinarith [hG.1, hG.2, hF.1, hF.2]
  have htotal := integral_add_compl hS hi
  have hprob : P.real S + P.real Sᶜ = 1 := by
    simpa only [probReal_univ] using (measureReal_add_measureReal_compl (μ := P) hS)
  have hel : (∫ ω in S, F ω - m ∂P) = (∫ ω in S, F ω ∂P) - m * P.real S := by
    rw [integral_sub hi.integrableOn (integrable_const m), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_comm _ m]
  have heh : (∫ ω in S, M - F ω ∂P) = M * P.real S - ∫ ω in S, F ω ∂P := by
    rw [integral_sub (integrable_const M) hi.integrableOn, integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_comm _ M]
  rw [hel, heh]
  have hpm := congrArg (m * ·) hprob
  have hpM := congrArg (M * ·) hprob
  constructor <;> nlinarith [hb.1, hb.2, hpm, hpM]

end BCCK.StoppedSupermean
