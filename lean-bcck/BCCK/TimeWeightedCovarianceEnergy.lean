module

public import BCCK.RandomCovarianceEnergy

/-! # Exact time-dependent expected covariance-energy majorants

A separate original second-moment bound is allowed at each time. Genuine
Tonelli and the actual spatial covariance estimate retain that time dependence;
no supremum over future times or constant global moment bound is introduced.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.TimeWeightedCovarianceEnergy

variable {A Ω X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace X]
  (ν : Measure A) (P : Measure Ω) [SFinite ν] [SFinite P]
  (μ : Measure X) [SFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K))
  (g : A × X → ℝ) (hg : Measurable g)
  (U : (A × Ω) × X → ℝ) (hU : Measurable U)

/-- Literal weighting on the original physical scalar field. -/
def weighted (q : (A × Ω) × X) : ℝ := g (q.1.1, q.2) * U q

include hg hU in
/-- Actual joint scalar measurability is preserved. -/
theorem measurable_weighted : Measurable (weighted g U) :=
  (hg.comp (measurable_fst.fst.prodMk measurable_snd)).mul hU

include hK hg hU in
/-- Original time-dependent moments give the literal integral of time-dependent energies. -/
theorem energy_le (M : A → ℝ) (hM : ∀ᵐ a ∂ν, 0 ≤ M a)
    (hsecond : ∀ᵐ a ∂ν, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((a, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal (M a)) :
    AdmissibleJointFields.energy (ν.prod P) μ (K := K) (weighted g U) ≤
      ∫⁻ a, ENNReal.ofReal (M a) * AdmissibleTests.energy μ K (fun y ↦ g (a, y)) ∂ν := by
  rw [JointCovarianceEnergy.energy_prod μ hK ν P (measurable_weighted g hg U hU)]
  apply lintegral_mono_ae
  filter_upwards [hM, hsecond] with a hMa hsa
  exact RandomCovarianceEnergy.energy_weighted_le P μ hK
    (fun y ↦ g (a, y)) (hg.comp (measurable_const.prodMk measurable_id))
    (fun q : Ω × X ↦ U ((a, q.1), q.2))
    (hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    (M a) hMa hsa

end BCCK.TimeWeightedCovarianceEnergy
