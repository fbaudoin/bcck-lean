module

public import BCCK.ContinuousPredictableBoxes
public import PAM.ContinuousMartingaleLimit
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Probability.Process.Adapted

/-! # Continuous versions of the actual predictable integral -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.ContinuousPredictableIntegral
open PredictableLocalization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The original global integral closes the actual horizon process in L². -/
theorem condExpL2_global (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    (condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (t : ℝ))
      (PredictableIntegral.integral basis f) : Lp ℝ 2 (IsonormalConstruction.law ι)) =
      PredictableMartingale.value basis f t := by
  have he := congrArg (PredictableIntegral.integral basis) (after_add_before basis t f)
  rw [map_add] at he
  rw [← he, map_add]
  change (condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (t : ℝ))
      (PredictableIntegral.integral basis (after basis t f)) : Lp ℝ 2 (IsonormalConstruction.law ι)) +
    (condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (t : ℝ))
      (PredictableMartingale.value basis f t) : Lp ℝ 2 (IsonormalConstruction.law ι)) = _
  rw [condExpL2_after_zero, PredictableMartingale.condExpL2_value_self]
  simp only [ZeroMemClass.coe_zero, zero_add]

/-- Exact conditional-expectation closure under the original complete probability measure. -/
theorem condExp_global (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    (IsonormalConstruction.law ι)[(PredictableIntegral.integral basis f :
      IsonormalConstruction.Sample ι → ℝ) | TemporalNoise.filtration basis (t : ℝ)]
      =ᵐ[IsonormalConstruction.law ι] PredictableMartingale.value basis f t := by
  have he := (Lp.memLp (PredictableIntegral.integral basis f)).condExpL2_ae_eq_condExp
    (𝕜 := ℝ) ((TemporalNoise.filtration basis).le (t : ℝ))
  rw [Lp.toLp_coeFn] at he
  change (fun ω ↦ (condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (t : ℝ))
    (PredictableIntegral.integral basis f) : Lp ℝ 2 (IsonormalConstruction.law ι)) ω) =ᵐ[_] _ at he
  rw [condExpL2_global] at he
  exact he.symm

/-- Existence of a genuine jointly measurable continuous modification of the actual integral. -/
def HasVersion (f : PredictableSigma.Space basis) : Prop :=
  ∃ g : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ,
    (∀ ω, Continuous (fun t ↦ g t ω)) ∧ Measurable (Function.uncurry g) ∧
      ∀ t, g t =ᵐ[IsonormalConstruction.law ι] PredictableMartingale.value basis f t

/-- The zero integral has an actual continuous zero version. -/
theorem hasVersion_zero : HasVersion basis 0 := by
  refine ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, measurable_const, ?_⟩
  intro t
  change _ =ᵐ[_] PredictableIntegral.integral basis (before basis t 0)
  rw [map_zero, map_zero]
  exact (Lp.coeFn_zero ℝ 2 (IsonormalConstruction.law ι)).symm

/-- Actual continuous versions add, with the original integral classes retained. -/
theorem HasVersion.add {f g : PredictableSigma.Space basis}
    (hf : HasVersion basis f) (hg : HasVersion basis g) : HasVersion basis (f + g) := by
  rcases hf with ⟨F, hFc, hFm, hF⟩
  rcases hg with ⟨G, hGc, hGm, hG⟩
  refine ⟨fun t ω ↦ F t ω + G t ω, fun ω ↦ (hFc ω).add (hGc ω), hFm.add hGm, ?_⟩
  intro t
  have he : PredictableMartingale.value basis (f + g) t =
      PredictableMartingale.value basis f t + PredictableMartingale.value basis g t := by
    simp only [PredictableMartingale.value, map_add]
  rw [he]
  exact ((hF t).add (hG t)).trans (Lp.coeFn_add _ _).symm

/-- Actual continuous versions respect real scalar multiplication. -/
theorem HasVersion.smul (c : ℝ) {f : PredictableSigma.Space basis}
    (hf : HasVersion basis f) : HasVersion basis (c • f) := by
  rcases hf with ⟨F, hFc, hFm, hF⟩
  refine ⟨fun t ω ↦ c • F t ω, fun ω ↦ (hFc ω).const_smul c, hFm.const_smul c, ?_⟩
  intro t
  have he : PredictableMartingale.value basis (c • f) t = c • PredictableMartingale.value basis f t := by
    simp only [PredictableMartingale.value, map_smul]
  rw [he]
  exact ((hF t).const_smul c).trans (Lp.coeFn_smul c _).symm

/-- The actual linear subspace of fields whose integral already has a continuous version. -/
def versionDomain : Submodule ℝ (PredictableSigma.Space basis) where
  carrier := {f | HasVersion basis f}
  zero_mem' := hasVersion_zero basis
  add_mem' := HasVersion.add basis
  smul_mem' := HasVersion.smul basis

/-- Genuine predictable box integrals belong to the continuous-version domain. -/
theorem box_mem (a b : ℝ≥0) (hab : a ≤ b) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    ContinuousPredictableBoxes.box basis a b S hS v ∈ versionDomain basis :=
  ⟨ContinuousPredictableBoxes.process basis a b S v,
    ContinuousPredictableBoxes.continuous_process basis a b S v,
    ContinuousPredictableBoxes.measurable_process basis a b S hS v,
    ContinuousPredictableBoxes.process_ae basis a b hab S hS v⟩

/-- Actual expected absolute value is bounded by the original L² norm. -/
theorem integral_abs_le_enorm (X : Lp ℝ 2 (IsonormalConstruction.law ι)) :
    ENNReal.ofReal (∫ ω, |X ω| ∂IsonormalConstruction.law ι) ≤ ‖X‖ₑ := by
  have hi : Integrable X (IsonormalConstruction.law ι) :=
    (Lp.memLp X).integrable (by norm_num)
  rw [show (fun ω ↦ |X ω|) = (fun ω ↦ ‖X ω‖) by
    funext ω; exact (Real.norm_eq_abs _).symm]
  rw [ofReal_integral_norm_eq_lintegral_enorm hi, Lp.enorm_def,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable X)]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Geometrically accurate field approximants give the actual rapid terminal error bound. -/
theorem terminal_error_bound (f : PredictableSigma.Space basis) (u : ℕ → PredictableSigma.Space basis)
    (hu : ∀ n, dist (u n) f ≤ (1 / 4 : ℝ) ^ (n + 1)) (n : ℕ) :
    ENNReal.ofReal (∫ ω, |PredictableIntegral.integral basis (u (n + 1)) ω -
      PredictableIntegral.integral basis (u n) ω| ∂IsonormalConstruction.law ι) ≤
      ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 := by
  let X := PredictableIntegral.integral basis (u (n + 1)) - PredictableIntegral.integral basis (u n)
  have hi : ENNReal.ofReal (∫ ω, |PredictableIntegral.integral basis (u (n + 1)) ω -
      PredictableIntegral.integral basis (u n) ω| ∂IsonormalConstruction.law ι) ≤ ‖X‖ₑ := by
    convert integral_abs_le_enorm X using 1
    congr 1
    exact integral_congr_ae ((Lp.coeFn_sub _ _).symm.fun_comp abs)
  have hd : ‖X‖ ≤ (1 / 4 : ℝ) ^ n := by
    dsimp only [X]
    rw [← dist_eq_norm, (PredictableIntegral.integral basis).isometry.dist_eq]
    calc
      _ ≤ dist (u (n + 1)) f + dist f (u n) := dist_triangle _ _ _
      _ ≤ (1 / 4 : ℝ) ^ ((n + 1) + 1) + (1 / 4 : ℝ) ^ (n + 1) :=
        add_le_add (hu (n + 1)) (by simpa only [dist_comm] using hu n)
      _ ≤ (1 / 4 : ℝ) ^ n := by
        rw [pow_succ, pow_succ]
        nlinarith [pow_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ)) n]
  calc
    _ ≤ ‖X‖ₑ := hi
    _ = ENNReal.ofReal ‖X‖ := (ofReal_norm X).symm
    _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hd
    _ = ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 := by
      have hp : (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [hp, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]

/-- Rapid approximation by actual continuous versions produces an actual continuous limit version. -/
theorem hasVersion_of_fast_approximation (f : PredictableSigma.Space basis)
    (u : ℕ → PredictableSigma.Space basis) (hv : ∀ n, HasVersion basis (u n))
    (hu : ∀ n, dist (u n) f ≤ (1 / 4 : ℝ) ^ (n + 1)) : HasVersion basis f := by
  choose g hgc hgm hge using hv
  have hga n : StronglyAdapted (PredictableSigma.filtration basis) (g n) := by
    intro t
    exact (CompletedPastMeasurability.measurable_of_ae_eq basis (t : ℝ)
      (PredictableMartingale.measurable_value basis (u n) t) (hge n t)).stronglyMeasurable
  have hmart n : Martingale (g n) (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
    (PredictableMartingale.martingale basis (u n)).congr (hga n) (fun t ↦ (hge n t).symm)
  let X (n : ℕ) : IsonormalConstruction.Sample ι → ℝ :=
    fun ω ↦ PredictableIntegral.integral basis (u (n + 1)) ω - PredictableIntegral.integral basis (u n) ω
  have hXi n : Integrable (X n) (IsonormalConstruction.law ι) :=
    ((Lp.memLp _).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))).sub
      ((Lp.memLp _).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞)))
  have hclosed n t : (fun ω ↦ g (n + 1) t ω - g n t ω) =ᵐ[IsonormalConstruction.law ι]
      (IsonormalConstruction.law ι)[X n | PredictableSigma.filtration basis t] := by
    exact ((condExp_sub
      ((Lp.memLp _).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞)))
      ((Lp.memLp _).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))) _).trans
        (((condExp_global basis (u (n + 1)) t).trans (hge (n + 1) t).symm).sub
          ((condExp_global basis (u n) t).trans (hge n t).symm))).symm
  have hfast n : ENNReal.ofReal (∫ ω, |X n ω| ∂IsonormalConstruction.law ι) ≤
      ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 := terminal_error_bound basis f u hu n
  let D : ℕ → ℝ≥0 := Classical.choose (TopologicalSpace.exists_dense_seq (α := ℝ≥0))
  have hD : DenseRange D := Classical.choose_spec (TopologicalSpace.exists_dense_seq (α := ℝ≥0))
  have hun : Tendsto u atTop (𝓝 f) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
      (by norm_num : (1 / 4 : ℝ) < 1)
    exact squeeze_zero (fun n ↦ dist_nonneg) hu
      (by simpa only [pow_succ, zero_mul] using hp.mul_const (1 / 4 : ℝ))
  refine ⟨PAM.ContinuousMartingaleLimit.version g D,
    PAM.ContinuousMartingaleLimit.continuous_version g D hD hgc,
    PAM.ContinuousMartingaleLimit.measurable_version g D hgm, ?_⟩
  intro t
  apply PAM.ContinuousMartingaleLimit.version_ae_eq_of_tendstoInMeasure
    (𝓕 := PredictableSigma.filtration basis) g X hgc hgm
    (fun n ↦ (hmart (n + 1)).sub (hmart n)) hXi hclosed hfast D hD t _
  have ht : Tendsto (fun n ↦ PredictableMartingale.value basis (u n) t) atTop
      (𝓝 (PredictableMartingale.value basis f t)) :=
    (((PredictableIntegral.integral basis).continuous.comp (before basis t).continuous).tendsto f).comp hun
  exact TendstoInMeasure.congr_left (fun n ↦ (hge n t).symm)
    (tendstoInMeasure_of_tendsto_Lp ht)

/-- The continuous-version domain is genuinely closed by the rapid martingale-limit construction. -/
theorem isClosed_versionDomain : IsClosed (versionDomain basis : Set (PredictableSigma.Space basis)) := by
  apply isClosed_of_closure_subset
  intro f hf
  have ha n : ∃ z ∈ (versionDomain basis : Set (PredictableSigma.Space basis)),
      dist f z < (1 / 4 : ℝ) ^ (n + 1) :=
    Metric.mem_closure_iff.mp hf _ (by positivity)
  choose u hum hud using ha
  exact hasVersion_of_fast_approximation basis f u hum
    (fun n ↦ by simpa only [dist_comm] using (hud n).le)

/-- Every original conventional predictable L² field admits an actual continuous integral version. -/
theorem hasVersion (f : PredictableSigma.Space basis) : HasVersion basis f := by
  have he : versionDomain basis = ⊤ :=
    eq_top_of_boxes basis (versionDomain basis) (isClosed_versionDomain basis)
      (fun a b hab S hS v ↦ box_mem basis a b hab S hS v)
  change f ∈ versionDomain basis
  rw [he]
  exact Submodule.mem_top

/-- An actual selected jointly measurable continuous version of the original integral. -/
def process (f : PredictableSigma.Space basis) : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  Classical.choose (hasVersion basis f)

/-- Every selected sample path is continuous, including repaired exceptional samples. -/
theorem continuous_process (f : PredictableSigma.Space basis) (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t ↦ process basis f t ω) := (Classical.choose_spec (hasVersion basis f)).1 ω

/-- Joint measurability holds for the actual selected version. -/
theorem measurable_process (f : PredictableSigma.Space basis) :
    Measurable (Function.uncurry (process basis f)) := (Classical.choose_spec (hasVersion basis f)).2.1

/-- At every deterministic time the selected process is the already constructed integral class. -/
theorem process_ae (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    process basis f t =ᵐ[IsonormalConstruction.law ι] PredictableMartingale.value basis f t :=
  (Classical.choose_spec (hasVersion basis f)).2.2 t

/-- Null augmentation makes each actual continuous-process section past measurable. -/
theorem measurable_process_past (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    Measurable[TemporalNoise.filtration basis (t : ℝ)] (process basis f t) :=
  CompletedPastMeasurability.measurable_of_ae_eq basis (t : ℝ)
    (PredictableMartingale.measurable_value basis f t) (process_ae basis f t)

/-- The selected process is a genuine martingale in the actual completed natural filtration. -/
theorem martingale_process (f : PredictableSigma.Space basis) :
    Martingale (process basis f) (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
  (PredictableMartingale.martingale basis f).congr
    (fun t ↦ (measurable_process_past basis f t).stronglyMeasurable)
    (fun t ↦ (process_ae basis f t).symm)

/-- The continuous adapted process is genuinely strongly progressive. -/
theorem stronglyProgressive_process (f : PredictableSigma.Space basis) :
    IsStronglyProgressive (PredictableSigma.filtration basis) (process basis f) :=
  by
  have ha : StronglyAdapted (PredictableSigma.filtration basis) (process basis f) :=
    fun t ↦ (measurable_process_past basis f t).stronglyMeasurable
  exact ha.isStronglyProgressive_of_continuous (continuous_process basis f)

/-- Every selected time section remains square integrable under the original law. -/
theorem memLp_process (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    MemLp (process basis f t) 2 (IsonormalConstruction.law ι) :=
  (memLp_congr_ae (process_ae basis f t)).mpr (Lp.memLp _)

/-- The original global stochastic integral closes this very continuous version. -/
theorem condExp_process (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    (IsonormalConstruction.law ι)[(PredictableIntegral.integral basis f :
      IsonormalConstruction.Sample ι → ℝ) | TemporalNoise.filtration basis (t : ℝ)]
      =ᵐ[IsonormalConstruction.law ι] process basis f t :=
  (condExp_global basis f t).trans (process_ae basis f t).symm

/-- The continuous version retains the exact original energy, with no new isometry premise. -/
theorem process_energy (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    (∫ ω, process basis f t ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ p, ‖PredictableSigma.pullback basis (before basis t f) p‖ ^ 2
        ∂PredictableSigma.physicalMeasure :=
  (integral_congr_ae ((process_ae basis f t).fun_comp (fun z : ℝ ↦ z ^ 2))).trans
    (PredictableIntegral.integral_energy basis (before basis t f))

end BCCK.ContinuousPredictableIntegral
