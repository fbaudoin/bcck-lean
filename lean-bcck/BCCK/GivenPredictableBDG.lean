module
public import BCCK.BoundedPredictableGrid
public import BCCK.GivenBoundedBracket
public import BCCK.GivenBracketCap
public import BCCK.BracketCutoff
public import BCCK.ExtendedMomentBound

/-! # The original predictable Itô bracket inequality at every real order at least two -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.GivenPredictableBDG

open PAM.HilbertStepEnergy (timeMeasure)
open GivenBracketConvergence (bracket)
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "Pr" => GivenPredictableIntegral.process D basis
local notation "Tμ" => timeMeasure.prod P
local notation "C" => GivenGridBracket.constant

/-- Finite supported approximants are constructed from the genuine bounded original integrand. -/
theorem moment_le_bounded (T R : ℝ≥0) (p : ℝ) (hp : 2 ≤ p)
    (ψ : ℝ≥0 × Ω → H) (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 Tμ)
    (hBound : ∀ q, ‖ψ q‖ ≤ R) :
    Integrable (fun ω ↦ |Pr ψ hψ hLp T ω|^p) P ∧
      (∫ ω, |Pr ψ hψ hLp T ω|^p ∂P) ≤ C p * ∫ ω, (bracket T ψ ω)^(p/2) ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let g := GivenItoLpContinuity.cutoff T ψ
  let hg := GivenItoLpContinuity.stronglyPredictable_cutoff D T ψ hψ
  let hg₂ := GivenItoLpContinuity.memLp_cutoff T ψ hLp
  have hgm : AEStronglyMeasurable[D.filtration.predictable] (hg₂.toLp g) Tμ :=
    hg.aestronglyMeasurable.congr hg₂.coeFn_toLp.symm
  have hzero : ∀ᵐ q ∂Tμ, q.1 ∉ Ioc 0 T → hg₂.toLp g q = 0 := by
    filter_upwards [hg₂.coeFn_toLp] with q hq hn
    rw [hq]
    exact BracketCutoff.zero_off T ψ q (fun h ↦ hn h.1)
  have hbn : ∀ᵐ q ∂Tμ, ‖hg₂.toLp g q‖ ≤ R := by
    filter_upwards [hg₂.coeFn_toLp] with q hq
    rw [hq]
    exact BracketCutoff.norm_le T R ψ hBound q
  obtain ⟨A,hA⟩ := BoundedPredictableGrid.exists_sequence_bounded
    D.filtration P T R (hg₂.toLp g) hgm hzero hbn
  have hM (n : ℕ) : Integrable (fun ω ↦ |Pr (A n).field (A n).stronglyPredictable (A n).memLp T ω|^p) P ∧
      (∫ ω, |Pr (A n).field (A n).stronglyPredictable (A n).memLp T ω|^p ∂P) ≤
        C p * ∫ ω, (bracket T (A n).field ω)^(p/2) ∂P := by
    have hh := GivenGridPathBracket.moment_le (A n).time (A n).monotone (A n).direction
      (A n).selector D basis (A n).measurable_selector p hp (A n).cells (A n).start
    simpa only [(A n).terminal,bracket] using hh
  have h := GivenBoundedBracket.moment_le_of_approx D basis T R p (C p) hp
    (GivenGridBracket.constant_pos p hp).le
    (fun n ↦ (A n).field) g (fun n ↦ (A n).stronglyPredictable) hg (fun n ↦ (A n).memLp) hg₂
    hA (fun n ↦ (A n).bound) (BracketCutoff.norm_le T R ψ hBound) hM
  have he : (fun ω ↦ |Pr g hg hg₂ T ω|^p) =ᵐ[P] (fun ω ↦ |Pr ψ hψ hLp T ω|^p) :=
    (GivenItoLpContinuity.process_cutoff_ae D basis T ψ hψ hLp).fun_comp (fun x : ℝ ↦ |x|^p)
  refine ⟨h.1.congr he,?_⟩
  rw [← integral_congr_ae he]
  simpa only [g,BracketCutoff.bracket_eq] using h.2

/-- Finite bracket moment gives true integrability and the original stochastic integral inequality. -/
theorem moment_le (T : ℝ≥0) (p : ℝ) (hp : 2 ≤ p)
    (ψ : ℝ≥0 × Ω → H) (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 Tμ)
    (hB : Integrable (fun ω ↦ (bracket T ψ ω)^(p/2)) P) :
    Integrable (fun ω ↦ |Pr ψ hψ hLp T ω|^p) P ∧
      (∫ ω, |Pr ψ hψ hLp T ω|^p ∂P) ≤ C p * ∫ ω, (bracket T ψ ω)^(p/2) ∂P := by
  apply GivenBracketCap.moment_le_of_caps D basis T p (C p) hp (GivenGridBracket.constant_pos p hp).le
    ψ hψ hLp hB
  intro n
  exact moment_le_bounded D basis T (n : ℝ≥0) p hp
    (fun q ↦ RadialCap.cap n (ψ q))
    (@RadialCap.stronglyMeasurable_cap H _ _ (ℝ≥0 × Ω) D.filtration.predictable (n : ℝ≥0) ψ hψ)
    (RadialCap.memLp_cap n hLp) (fun q ↦ RadialCap.norm_cap_le_radius n (ψ q))

/-- The source inequality holds in extended expectation for every original predictable L² integrand. -/
theorem lintegral_le (T : ℝ≥0) (p : ℝ) (hp : 2 ≤ p)
    (ψ : ℝ≥0 × Ω → H) (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 Tμ) :
    (∫⁻ ω, ENNReal.ofReal (|Pr ψ hψ hLp T ω|^p) ∂P) ≤ ENNReal.ofReal (C p) *
      ∫⁻ ω, ENNReal.ofReal ((bracket T ψ ω)^(p/2)) ∂P := by
  apply ExtendedMomentBound.lintegral_le_of_integrable_bound _ _
    ((GivenBracketCap.bracket_integrable D T ψ hLp).aemeasurable.pow_const _)
    (Eventually.of_forall (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (Eventually.of_forall (fun _ ↦ Real.rpow_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) _))
    (C p) (GivenGridBracket.constant_pos p hp)
  exact moment_le D basis T p hp ψ hψ hLp

end BCCK.GivenPredictableBDG
