module
public import BCCK.GivenGaussianSteps
public import BCCK.FiniteGaussianMomentStep
public import Mathlib.Probability.Martingale.Basic

/-! # Actual finite-selection Gaussian martingale on an original time grid -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.GivenGaussianGrid

variable {Ω H J : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  (t : ℕ → ℝ≥0) (ht : Monotone t) (u : ℕ → J → H) (L : ℕ → Ω → J)
  (hL : ∀ k, Measurable[D.filtration (t k)] (L k))

def filtration : Filtration ℕ mΩ where
  seq k := D.filtration (t k)
  mono' _ _ hab := D.filtration.mono (ht hab)
  le' k := D.filtration.le (t k)

include t in
/-- Each component is an actual original Gaussian interval increment. -/
def rows (k : ℕ) (ω : Ω) (j : J) : ℝ :=
  PAM.GaussianGridLaw.increment D.indexedNoise (t k) (t (k+1)) (u k j) ω

def step (k : ℕ) (ω : Ω) : ℝ := rows D t u k ω (L k ω)

def process : ℕ → Ω → ℝ
  | 0 => 0
  | k+1 => process k + step D t u L k

def variance (k : ℕ) (j : J) : ℝ≥0 :=
  GivenGaussianSteps.variance (t k) (t (k+1)) (u k j)

include ht in
omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [P.IsComplete] in
theorem rows_hasLaw (k : ℕ) (j : J) :
    HasLaw (fun ω ↦ rows D t u k ω j) (gaussianReal 0 (variance t u k j)) P :=
  GivenGaussianSteps.hasLaw D _ _ (ht (Nat.le_succ _)) _

omit [MeasurableSpace J] [MeasurableSingletonClass J] [P.IsComplete] in
theorem step_eq_sum (k : ℕ) : step D t u L k =
    fun ω ↦ ∑ j : J, (L k ⁻¹' {j}).indicator (fun ω ↦ rows D t u k ω j) ω := by
  classical
  funext ω
  symm
  rw [Finset.sum_eq_single (L k ω)]
  · simp [step]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

include ht hL in
theorem measurable_step (k : ℕ) : Measurable[D.filtration (t (k+1))] (step D t u L k) := by
  rw [step_eq_sum]
  apply Finset.measurable_sum
  intro j hj
  refine Measurable.indicator ?_ ((measurableSet_singleton j).preimage
    ((hL k).mono (D.filtration.mono (ht (Nat.le_succ k))) le_rfl))
  exact (D.measurable_indexedNoise_past (t (k+1)) _).sub
    ((D.measurable_indexedNoise_past (t k) _).mono (D.filtration.mono (ht (Nat.le_succ k))) le_rfl)

include ht hL in
theorem measurable_process (k : ℕ) : Measurable[D.filtration (t k)] (process D t u L k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (ih.mono (D.filtration.mono (ht (Nat.le_succ k))) le_rfl).add
      (measurable_step D t ht u L hL k)

include ht hL in
theorem memLp_step (k : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (step D t u L k) q P :=
  FiniteGaussianStep.memLp_select (L k) ((hL k).mono (D.filtration.le _) le_rfl)
    (rows D t u k) (variance t u k) (rows_hasLaw D t ht u k) q hq

include ht hL in
theorem memLp_process (q : ℝ≥0∞) (hq : q ≠ ⊤) (k : ℕ) :
    MemLp (process D t u L k) q P := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih => exact ih.add (memLp_step D t ht u L hL k q hq)

include ht hL in
theorem setIntegral_step_zero {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
    (k : ℕ) (S : Set Ω) (hS : MeasurableSet[D.filtration (t k)] S) :
    (∫ ω in S, step D t u L k ω ∂P) = 0 := by
  classical
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let E (j : J) := S ∩ L k ⁻¹' {j}
  have hE (j : J) : MeasurableSet[D.filtration (t k)] (E j) :=
    hS.inter ((measurableSet_singleton j).preimage (hL k))
  have hEm (j : J) : MeasurableSet (E j) := D.filtration.le _ _ (hE j)
  have hRowInt (j : J) : Integrable (fun ω ↦ rows D t u k ω j) P :=
    ((rows_hasLaw D t ht u k j).hasGaussianLaw).integrable
  have hwhole : S.indicator (step D t u L k) =
      fun ω ↦ ∑ j : J, (E j).indicator (fun ω ↦ rows D t u k ω j) ω := by
    funext ω
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, step_eq_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : L k ω = j
      · simp [E, Set.indicator_of_mem, hω, hj]
      · simp [E, Set.indicator_of_notMem, hω, hj]
    · simp [E, hω]
  rw [← integral_indicator (D.filtration.le _ _ hS), hwhole,
    integral_finsetSum _ (fun j _ ↦ (hRowInt j).indicator (hEm j))]
  apply Finset.sum_eq_zero
  intro j _
  let χ : Ω → ℝ := (E j).indicator (fun _ ↦ 1)
  have hχ : Measurable[D.filtration (t k)] χ := measurable_const.indicator (hE j)
  have hI : IndepFun χ (fun ω ↦ rows D t u k ω j) P := (GivenGaussianSteps.independent D basis (t k) (t (k+1)) (ht (Nat.le_succ k))
    (fun _ : Unit ↦ u k j) χ hχ).comp measurable_id (measurable_pi_apply ())
  have hProd : (∫ ω, χ ω * rows D t u k ω j ∂P) = 0 := by
    rw [hI.integral_fun_mul_eq_mul_integral ((hχ.mono (D.filtration.le _) le_rfl).aestronglyMeasurable)
      (hRowInt j).aestronglyMeasurable]
    change _ * (∫ ω, PAM.GaussianGridLaw.increment D.indexedNoise _ _ _ ω ∂P) = 0
    rw [PAM.GaussianGridLaw.integral_increment, mul_zero]
  refine (integral_congr_ae (Filter.Eventually.of_forall ?_)).trans hProd
  intro ω
  by_cases h : ω ∈ E j <;> simp [χ, h]

include ht hL in
theorem martingale {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) :
    Martingale (process D t u L) (filtration D t ht) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hInt (k : ℕ) : Integrable (process D t u L k) P :=
    (memLp_process D t ht u L hL 1 (by simp) k).integrable le_rfl
  apply martingale_of_setIntegral_eq_succ
    (fun k ↦ (measurable_process D t ht u L hL k).stronglyMeasurable) hInt
  intro k S hS
  change _ = ∫ ω in S, process D t u L k ω + step D t u L k ω ∂P
  rw [integral_add (hInt k).integrableOn
    ((memLp_step D t ht u L hL k 1 (by simp)).integrable le_rfl).integrableOn,
    setIntegral_step_zero D t ht u L hL basis k S hS, add_zero]

include ht hL in
theorem moment_step {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
    (k : ℕ) (p : ℝ) (hp : 2 ≤ p) :
    (∫ ω, |process D t u L (k+1) ω|^p ∂P) ≤ (∫ ω, |process D t u L k ω|^p ∂P) +
      GaussianIncrement.constant p * ∫ ω, |process D t u L k ω|^(p-2) * (variance t u k (L k ω) : ℝ)
        + (variance t u k (L k ω) : ℝ)^(p/2) ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hM := measurable_process D t ht u L hL k
  have hY : Measurable (rows D t u k) := Measurable.of_eval
    (fun j ↦ (D.indexedNoise.measurable _ _).sub (D.indexedNoise.measurable _ _))
  exact FiniteGaussianStep.integral_le p hp _ (hM.mono (D.filtration.le _) le_rfl)
    (memLp_process D t ht u L hL _ (by simp) _) _ ((hL k).mono (D.filtration.le _) le_rfl)
    _ hY _ (rows_hasLaw D t ht u k)
    (GivenGaussianSteps.independent D basis _ _ (ht (Nat.le_succ k)) _ _ (hM.prodMk (hL k)))

end BCCK.GivenGaussianGrid
