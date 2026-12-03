module

public import BCCK.PredictableMartingale
public import BCCK.L2ZeroExtension

/-! # Actual finite-horizon and locally square-integrable predictable integrals

Finite-horizon data are integrated by genuine original-measure isometric zero
extension. No global-in-time energy premise is imposed. Actual consistency of
horizon classes gives the conditional-expectation martingale for locally L² data.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.LocallyPredictableIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The actual conventional predictable horizon event. -/
def horizon (t : ℝ≥0) : Set (ℝ≥0 × IsonormalConstruction.Sample ι) := (Ioi t ×ˢ univ)ᶜ

omit [CompleteSpace H] in
/-- Actual conventional predictability of each finite horizon. -/
theorem measurableSet_horizon (t : ℝ≥0) : MeasurableSet[PredictableSigma.sigma basis] (horizon (ι := ι) t) :=
  (PredictableLocalization.measurableSet_after basis t).compl

/-- Finite-horizon predictable L² under the original restricted predictable measure. -/
abbrev Space (t : ℝ≥0) := Lp (m := PredictableSigma.sigma basis) H 2 ((PredictableSigma.measure basis).restrict (horizon (ι := ι) t))

/-- Actual original-measure zero extension into global predictable L². -/
def extend (t : ℝ≥0) : Space basis t →ₗᵢ[ℝ] PredictableSigma.Space basis :=
by
  letI : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  exact L2ZeroExtension.extension (horizon t) (measurableSet_horizon basis t)

/-- Genuine stochastic integral of finite-horizon predictable data, with no global-energy assumption. -/
def integral (t : ℝ≥0) : Space basis t →ₗᵢ[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
  (PredictableIntegral.integral basis).comp (extend basis t)

/-- Actual global class of the zero-extended local data, not a postulated extension. -/
def globalClass (t : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon t))) : PredictableSigma.Space basis :=
  extend basis t (hψ.toLp ψ)

omit [CompleteSpace H] in
/-- The actual global representative is exactly zero-extended original local data a.e. -/
theorem globalClass_ae (t : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon t))) :
    (globalClass basis t ψ hψ : ℝ≥0 × IsonormalConstruction.Sample ι → H) =ᵐ[
      PredictableSigma.measure basis] (horizon t).indicator ψ :=
by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  exact L2ZeroExtension.extension_toLp_ae (horizon t) (measurableSet_horizon basis t) ψ hψ

/-- The actual local stochastic value from the originally supplied finite-horizon data. -/
def value (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H) (t : ℝ≥0)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon t))) :
    Lp ℝ 2 (IsonormalConstruction.law ι) := integral basis t (hψ.toLp ψ)

/-- Exact local expected-square energy in the original restricted predictable measure. -/
theorem value_energy (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H) (t : ℝ≥0)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon t))) :
    (∫ ω, value basis ψ t hψ ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ p, ‖ψ p‖ ^ 2 ∂(PredictableSigma.measure basis).restrict (horizon t) := by
  calc
    _ = ‖value basis ψ t hψ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun _ ↦ by ring)
    _ = ‖hψ.toLp ψ‖ ^ 2 := by rw [value, (integral basis t).norm_map]
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp] with p hp
      rw [hp, real_inner_self_eq_norm_sq]

/-- The local energy is the literal original positive-time and probability double integral. -/
theorem value_energy_time (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H) (t : ℝ≥0)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon t))) :
    (∫ ω, value basis ψ t hψ ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, ‖ψ (r.toNNReal, ω)‖ ^ 2 ∂IsonormalConstruction.law ι := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  have hm := (PredictableSigma.measurePreserving_lift basis).restrict_preimage (measurableSet_horizon basis t)
  have he : PredictableSigma.lift ⁻¹' horizon (ι := ι) t = Iic (t : ℝ) ×ˢ univ := by
    ext p
    simp only [horizon, mem_preimage, mem_compl_iff, mem_prod, mem_Ioi, mem_univ,
      and_true, PredictableSigma.lift, not_lt, Real.toNNReal_le_iff_le_coe, mem_Iic]
  have hcomp := hψ.comp_measurePreserving hm
  have hi := (memLp_two_iff_integrable_sq_norm hcomp.aestronglyMeasurable).mp hcomp
  change Integrable (fun p ↦ ‖ψ (PredictableSigma.lift p)‖ ^ 2)
    (PredictableSigma.physicalMeasure.restrict (PredictableSigma.lift ⁻¹' horizon t)) at hi
  have hmap : AEStronglyMeasurable (fun p ↦ ‖ψ p‖ ^ 2)
      (Measure.map PredictableSigma.lift
        (PredictableSigma.physicalMeasure.restrict (PredictableSigma.lift ⁻¹' horizon t))) := by
    rw [hm.map_eq]
    exact hψ.aestronglyMeasurable.norm.pow 2
  rw [value_energy, ← hm.map_eq, integral_map hm.measurable.aemeasurable hmap]
  rw [he, PredictableSigma.physicalMeasure, ← Measure.restrict_prod_eq_prod_univ] at hi ⊢
  rw [integral_prod _ hi, TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
  rfl

omit [CompleteSpace H] in
/-- Actual zero-extended local classes agree after restriction to any earlier horizon. -/
theorem before_globalClass (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (s t : ℝ≥0) (hst : s ≤ t)
    (hψs : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon s)))
    (hψt : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon t))) :
    PredictableLocalization.before basis s (globalClass basis t ψ hψt) = globalClass basis s ψ hψs := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  change L2Indicator.contraction (horizon s) (measurableSet_horizon basis s)
    (globalClass basis t ψ hψt) = globalClass basis s ψ hψs
  have hsub : horizon (ι := ι) s ⊆ horizon t := by
    intro p hp ht
    exact hp ⟨lt_of_le_of_lt hst ht.1, mem_univ _⟩
  apply Lp.ext
  filter_upwards [L2Indicator.contraction_ae (horizon s) (measurableSet_horizon basis s)
      (globalClass basis t ψ hψt), globalClass_ae basis t ψ hψt, globalClass_ae basis s ψ hψs]
    with p hcut hT hS
  rw [hcut, hS]
  by_cases hp : p ∈ horizon (ι := ι) s
  · simp only [indicator_of_mem hp, hT, indicator_of_mem (hsub hp)]
  · simp only [indicator_of_notMem hp]

/-- A global zero extension gives the same actual stochastic value on every earlier local horizon. -/
theorem global_value_eq_local (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (s t : ℝ≥0) (hst : s ≤ t)
    (hψs : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon s)))
    (hψt : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon t))) :
    PredictableMartingale.value basis (globalClass basis t ψ hψt) s = value basis ψ s hψs := by
  change PredictableIntegral.integral basis
    (PredictableLocalization.before basis s (globalClass basis t ψ hψt)) = _
  rw [before_globalClass basis ψ s t hst hψs hψt]
  rfl

/-- Genuine chosen-representative adaptation for arbitrary locally square-integrable predictable data. -/
theorem measurable_value (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H) (t : ℝ≥0)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon t))) :
    Measurable[TemporalNoise.filtration basis (t : ℝ)]
      (value basis ψ t hψ : IsonormalConstruction.Sample ι → ℝ) := by
  have hm := PredictableMartingale.measurable_value basis (globalClass basis t ψ hψ) t
  rw [global_value_eq_local basis ψ t t le_rfl hψ hψ] at hm
  exact hm

/-- The original local stochastic values form a genuine martingale with no global energy assumption. -/
theorem martingale (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : ∀ t, MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon t))) :
    Martingale (fun t : ℝ≥0 ↦ (value basis ψ t (hψ t) : IsonormalConstruction.Sample ι → ℝ))
      (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) := by
  refine ⟨fun t ↦ (measurable_value basis ψ t (hψ t)).stronglyMeasurable, ?_⟩
  intro s t hst
  have he := PredictableMartingale.condExp_value basis (globalClass basis t ψ (hψ t)) s t hst
  rw [global_value_eq_local basis ψ t t le_rfl (hψ t) (hψ t),
    global_value_eq_local basis ψ s t hst (hψ s) (hψ t)] at he
  exact he

/-- Every genuinely locally square-integrable predictable stochastic integral starts at zero. -/
theorem value_zero (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2 ((PredictableSigma.measure basis).restrict (horizon 0))) :
    value basis ψ 0 hψ = 0 := by
  have he := PredictableMartingale.value_zero basis (globalClass basis 0 ψ hψ)
  rw [global_value_eq_local basis ψ 0 0 le_rfl hψ hψ] at he
  exact he

omit [CompleteSpace H] in
/-- Actual finite-horizon energy is integrable under the unchanged original time/probability product. -/
theorem integrable_energy_time (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H) (t : ℝ≥0)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon t))) :
    Integrable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ ‖ψ (p.1.toNNReal, p.2)‖ ^ 2)
      ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (IsonormalConstruction.law ι)) := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  have hm := (PredictableSigma.measurePreserving_lift basis).restrict_preimage (measurableSet_horizon basis t)
  have he : PredictableSigma.lift ⁻¹' horizon (ι := ι) t = Iic (t : ℝ) ×ˢ univ := by
    ext p
    simp only [horizon, mem_preimage, mem_compl_iff, mem_prod, mem_Ioi, mem_univ,
      and_true, PredictableSigma.lift, not_lt, Real.toNNReal_le_iff_le_coe, mem_Iic]
  have hcomp := hψ.comp_measurePreserving hm
  have hi := (memLp_two_iff_integrable_sq_norm hcomp.aestronglyMeasurable).mp hcomp
  change Integrable (fun p ↦ ‖ψ (PredictableSigma.lift p)‖ ^ 2)
    (PredictableSigma.physicalMeasure.restrict (PredictableSigma.lift ⁻¹' horizon t)) at hi
  rw [he, PredictableSigma.physicalMeasure, ← Measure.restrict_prod_eq_prod_univ,
    TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic] at hi
  exact hi

/-- The finite-horizon isometry in the source's literal expectation-of-time-energy order. -/
theorem value_energy_expected (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H) (t : ℝ≥0)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon t))) :
    (∫ ω, value basis ψ t hψ ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (t : ℝ), ‖ψ (r.toNNReal, ω)‖ ^ 2) ∂IsonormalConstruction.law ι := by
  rw [value_energy_time]
  exact integral_integral_swap (integrable_energy_time basis ψ t hψ)

end BCCK.LocallyPredictableIntegral
