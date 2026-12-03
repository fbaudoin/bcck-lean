module

public import BCCK.WhiteMildCompetitor

/-! # The original white mild solution has its actual heat mean -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.WhiteMildMean

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

omit [SigmaFinite μ] in
theorem heat_mean_pos (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (hpos : ∀ t > 0, ∀ x y, 0 < p t x y)
    (u₀ : X → ℝ) (hb : MemLp u₀ ∞ μ) (hn : 0 ≤ᵐ[μ] u₀)
    (hne : ¬ u₀ =ᵐ[μ] 0) (t : ℝ) (ht : 0 < t) (x : X) :
    0 < HeatInitialProfile.value μ p u₀ t x := by
  have hi := HeatInitialProfile.integrable μ p hmass u₀ hb t ht x
  have hn' : 0 ≤ᵐ[μ] fun y ↦ p t x y * u₀ y :=
    hn.mono (fun y hy ↦ mul_nonneg (hpos t ht x y).le hy)
  rw [HeatInitialProfile.value, ite_eq_left ht, HeatSpatialSmoothing.average]
  by_contra! h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn' hi).mp
    (le_antisymm h (integral_nonneg_of_ae hn'))
  apply hne
  filter_upwards [hz] with y hy
  exact (mul_eq_zero.mp hy).resolve_left (hpos t ht x y).ne'

variable (u : WhiteMildCompetitor.Field μ p D)

theorem integral_process (T : ℝ≥0) (x : X) :
    ∫ ω, WhiteMildCompetitor.process μ p hp D basis u T x T ω ∂P = 0 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  unfold WhiteMildCompetitor.process GivenWhiteScalarIntegral.process
    GivenFiniteAdaptedIntegral.process GivenAdaptedIntegral.process GivenPredictableIntegral.process
  exact (integral_congr_ae (PAM.ContinuousIntegralVersion.process_ae_eq_original _ _ _ T)).trans
    (PAM.HorizonAdapted.process_mean_zero _ _ _ T)

variable (u₀ : X → ℝ) (β : ℝ)
  (v : WhiteMildCompetitor.Solution μ p hp D basis u₀ β)

theorem integral_value (T : ℝ≥0) (x : X) :
    (∫ ω, v.value ((T,x),ω) ∂P) = HeatInitialProfile.value μ p u₀ T x := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [integral_congr_ae (v.mild T x), integral_add (integrable_const _)
    (((WhiteMildCompetitor.memLp_process μ p hp D basis v.toField T x).integrable
      (by norm_num)).const_mul β),
    integral_const_mul, integral_process μ p hp D basis v.toField T x, mul_zero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem integral_value_pos (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (hpos : ∀ t > 0, ∀ x y, 0 < p t x y)
    (hb : MemLp u₀ ∞ μ) (hn : 0 ≤ᵐ[μ] u₀) (hne : ¬ u₀ =ᵐ[μ] 0)
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    0 < ∫ ω, v.value ((T,x),ω) ∂P := by
  rw [integral_value μ p hp D basis u₀ β v T x]
  exact heat_mean_pos μ p hmass hpos u₀ hb hn hne T hT x

end BCCK.WhiteMildMean
