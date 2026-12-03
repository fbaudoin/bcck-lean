module
public import BCCK.GivenGaussianGrid
public import BCCK.GivenPredictableIntegral
public import PAM.ElementaryHorizon

/-! # Exact embedding of original finite grid martingales in the original Itô integral -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.GivenGridIto

variable {Ω H J : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (t : ℕ → ℝ≥0) (ht : Monotone t) (u : ℕ → J → H) (L : ℕ → Ω → J)
  (hL : ∀ k, Measurable[D.filtration (t k)] (L k))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
abbrev presentation : PAM.SpatialCovarianceHilbert.Hilbert
    (PAM.SpatialCovarianceHilbert.ofGraphNoise G N) ≃ₗᵢ[ℝ] H :=
  HilbertNoisePresentation.equivalence basis
local notation "E" => presentation D basis

/-- A true finite selected direction on the nonnegative time grid. -/
def field (n : ℕ) (q : ℝ≥0 × Ω) : H := by
  classical
  exact ∑ k : Fin n, (Ioc (t k) (t ((k : ℕ)+1))).indicator (fun _ ↦ u k (L k q.2)) q.1

/-- An original finite atom for one direction and a genuine left-past event. -/
def atom (k : ℕ) (j : J) : PAM.IntrinsicSimpleIntegral.Atom N where
  left := t k
  right := t (k+1)
  ordered := ht (Nat.le_succ k)
  site := u k j
  coefficient := (L k ⁻¹' {j}).indicator (fun _ ↦ 1)
  measurable := by
    rw [← IsonormalFiltration.filtration_eq D basis]
    exact measurable_const.indicator ((measurableSet_singleton j).preimage (hL k))
  memLp := by
    let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    have hm : MeasurableSet (L k ⁻¹' {j}) :=
      (measurableSet_singleton j).preimage ((hL k).mono (D.filtration.le _) le_rfl)
    exact (memLp_const 1).indicator hm.nullMeasurableSet

/-- The finite family is added in the existing intrinsic presentation space. -/
def raw (n : ℕ) : PAM.IntrinsicSimpleIntegral.Raw N := by
  classical
  exact ∑ k : Fin n, ∑ j : J, Finsupp.single (atom D basis t ht u L hL k j) 1

omit [Fintype J] in
theorem equiv_atomVector (k : ℕ) (j : J) :
    E (PAM.ElementarySpatialField.atomVector G N (atom D basis t ht u L hL k j)) = u k j := by
  rw [PAM.ElementarySpatialField.atomVector, HilbertNoisePresentation.mass_eq_one, inv_one, one_smul]
  change HilbertNoisePresentation.realization basis (PAM.SpatialCovarianceHilbert.embed _
    (PAM.SpatialCovarianceHilbert.single _ (u k j) 1)) = u k j
  rw [HilbertNoisePresentation.realization_embed]
  change (Finsupp.single (u k j) (1 : ℝ)).sum (fun w c ↦ c • w) = _
  simp

theorem equiv_fieldMap (n : ℕ) (q : ℝ≥0 × Ω) :
    E (PAM.ElementarySpatialField.fieldMap G N (raw D basis t ht u L hL n) q.1 q.2) =
      field t u L n q := by
  classical
  unfold raw field
  simp only [map_sum, Finset.sum_apply, PAM.ElementarySpatialField.fieldMap,
    Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (L k q.2)]
  · by_cases hs : q.1 ∈ Ioc (t k) (t ((k : ℕ)+1))
    · simp only [PAM.ElementarySpatialField.atomField, PAM.PredictableStep.step, atom,
        indicator_of_mem hs, indicator_of_mem (show q.2 ∈ L k ⁻¹' {L k q.2} by simp),
        one_smul]
      exact equiv_atomVector D basis t ht u L hL k (L k q.2)
    · simp [PAM.ElementarySpatialField.atomField, PAM.PredictableStep.step, atom,hs]
  · intro j _ hj
    by_cases hs : q.1 ∈ Ioc (t k) (t ((k : ℕ)+1)) <;>
      simp [PAM.ElementarySpatialField.atomField, PAM.PredictableStep.step, atom,hs,Ne.symm hj]
  · simp

include basis ht hL in
theorem stronglyPredictable_field (n : ℕ) :
    StronglyMeasurable[D.filtration.predictable] (field t u L n) := by
  have h := PAM.ElementarySpatialField.stronglyPredictable_fieldMap G N (raw D basis t ht u L hL n)
  rw [← IsonormalFiltration.filtration_eq D basis] at h
  have hh := (E).continuous.comp_stronglyMeasurable h
  have he : (fun q : ℝ≥0 × Ω ↦ E
      (PAM.ElementarySpatialField.fieldMap G N (raw D basis t ht u L hL n) q.1 q.2)) =
      field t u L n := funext (equiv_fieldMap D basis t ht u L hL n)
  exact he ▸ hh

include D basis ht hL in
theorem memLp_field (n : ℕ) :
    MemLp (field t u L n) 2 (PAM.HilbertStepEnergy.timeMeasure.prod P) := by
  have he := PAM.ElementarySpatialField.memLp_fieldMap G N (raw D basis t ht u L hL n)
  exact (he.continuousLinearMap_comp (E).toContinuousLinearEquiv.toContinuousLinearMap).ae_eq
    (Eventually.of_forall (fun q ↦ equiv_fieldMap D basis t ht u L hL n q))

theorem integrand_eq_raw (n : ℕ) :
    GivenPredictableIntegral.integrand D basis (field t u L n)
      (stronglyPredictable_field D basis t ht u L hL n) (memLp_field D basis t ht u L hL n) =
        PAM.ElementaryPredictableLp.rawMap G N (raw D basis t ht u L hL n) := by
  apply Subtype.ext
  apply Lp.ext
  refine (GivenPredictableIntegral.rawClass_ae D basis _ _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (PAM.ElementaryPredictableLp.rawLp_ae_eq G N _).symm
  apply Eventually.of_forall
  intro q
  change (E).symm (field t u L n q) = _
  exact (congrArg ((E).symm) (equiv_fieldMap D basis t ht u L hL n q).symm).trans
    ((E).symm_apply_apply _)

theorem clipRaw_eq (n : ℕ) :
    PAM.ElementaryHorizon.clipRaw N (t n) (raw D basis t ht u L hL n) =
      raw D basis t ht u L hL n := by
  classical
  unfold raw
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [PAM.ElementaryHorizon.clipRaw,Finsupp.linearCombination_single,one_smul]
  congr 1
  have hk : t ((k : ℕ)+1) ≤ t n := ht (Nat.succ_le_of_lt k.isLt)
  simp [PAM.ElementaryHorizon.clipAtom,atom,min_eq_left hk,max_eq_right (ht (Nat.le_succ (k : ℕ)))]

theorem rawIntegralMap_eq (n : ℕ) (ω : Ω) :
    PAM.IntrinsicSimpleIntegral.rawIntegralMap N (raw D basis t ht u L hL n) ω =
      GivenGaussianGrid.process D t u L n ω := by
  classical
  have he (k : ℕ) :
      (∑ j : J, PAM.IntrinsicSimpleIntegral.atomIntegral N (atom D basis t ht u L hL k j) ω) =
        GivenGaussianGrid.step D t u L k ω := by
    rw [Finset.sum_eq_single (L k ω)]
    · simp [PAM.IntrinsicSimpleIntegral.atomIntegral, atom, GivenGaussianGrid.step,
        GivenGaussianGrid.rows, PAM.GaussianGridLaw.increment]
    · intro j _ hj
      simp [PAM.IntrinsicSimpleIntegral.atomIntegral,atom,Ne.symm hj]
    · simp
  simp only [raw, map_sum, Finset.sum_apply, PAM.IntrinsicSimpleIntegral.rawIntegralMap,
    Finsupp.linearCombination_single, one_smul, he]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ GivenGaussianGrid.step D t u L k ω) n]
  induction n with
  | zero => simp [GivenGaussianGrid.process]
  | succ n ih => rw [Finset.sum_range_succ, ih]; rfl

/-- The literal given finite terminal process equals the original constructed Itô value a.e. -/
theorem process_ae (n : ℕ) :
    GivenPredictableIntegral.process D basis (field t u L n)
      (stronglyPredictable_field D basis t ht u L hL n) (memLp_field D basis t ht u L hL n) (t n)
        =ᵐ[P] GivenGaussianGrid.process D t u L n := by
  rw [GivenPredictableIntegral.process,integrand_eq_raw]
  have h := PAM.ContinuousIntegralVersion.process_ae_eq G N
    (PAM.ElementaryPredictableLp.rawMap G N (raw D basis t ht u L hL n)) (t n)
  rw [PAM.HorizonAdapted.atTime_rawMap, clipRaw_eq] at h
  exact h.trans ((PAM.IntrinsicSimpleIntegral.integralMap_ae_eq N _).trans
    (Eventually.of_forall (rawIntegralMap_eq D basis t ht u L hL n)))

end BCCK.GivenGridIto
