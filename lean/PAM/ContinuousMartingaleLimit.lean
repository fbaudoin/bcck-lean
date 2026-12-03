module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Maximal control for continuous-martingale approximation

The weak maximal estimate used in the continuity construction is proved for
actual martingales, with no extra boundedness or right-continuity assumption.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Classical

noncomputable section

namespace PAM.ContinuousMartingaleLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Absolute value of an integrable real martingale is a nonnegative submartingale. -/
theorem submartingale_abs {𝓕 : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {M : ℕ → Ω → ℝ} (hM : Martingale M 𝓕 μ) :
    Submartingale (fun n ω ↦ |M n ω|) 𝓕 μ := by
  refine ⟨fun n ↦ by simpa only [Real.norm_eq_abs] using (hM.stronglyMeasurable n).norm,
    ?_, fun n ↦ (hM.integrable n).abs⟩
  intro i j hij
  filter_upwards [abs_condExp_ae_le_condExp_abs (m := 𝓕 i) (μ := μ) (M j),
    hM.condExp_ae_eq hij] with ω hbound hcond
  change |μ[M j | 𝓕 i] ω| ≤ μ[(fun x ↦ |M j x|) | 𝓕 i] ω at hbound
  rw [hcond] at hbound
  exact hbound

/-- Weak maximal control on a finite sampled martingale. Only terminal L¹
integrability is used, so fast L² approximations may be chosen without a Doob-Lp theorem. -/
theorem maximal_abs_le [IsFiniteMeasure μ]
    {𝓕 : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {M : ℕ → Ω → ℝ} (hM : Martingale M 𝓕 μ) (ε : ℝ≥0) (n : ℕ) :
    (ε : ℝ≥0∞) * μ {ω | ∃ k ≤ n, (ε : ℝ) ≤ |M k ω|} ≤
      ENNReal.ofReal (∫ ω, |M n ω| ∂μ) := by
  have h := maximal_ineq (submartingale_abs hM)
    (fun n ω ↦ abs_nonneg (M n ω)) (ε := ε) n
  have he : {ω | (ε : ℝ) ≤ (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun k ↦ |M k ω|)} =
      {ω | ∃ k ≤ n, (ε : ℝ) ≤ |M k ω|} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
  rw [he] at h
  exact h.trans (ENNReal.ofReal_le_ofReal
    (setIntegral_le_integral (hM.integrable n).abs (Eventually.of_forall (fun ω ↦ abs_nonneg _))))

variable {T : Type*} [LinearOrder T]

/-- A nondecreasing deterministic sampling of a filtration is a discrete filtration. -/
def sampledFiltration (𝓕 : Filtration T (inferInstance : MeasurableSpace Ω))
    (τ : ℕ → T) (hτ : Monotone τ) : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := 𝓕 (τ n)
  mono' _ _ h := 𝓕.mono (hτ h)
  le' n := 𝓕.le (τ n)

/-- Deterministic monotone sampling preserves the actual martingale property. -/
theorem martingale_sampled {𝓕 : Filtration T (inferInstance : MeasurableSpace Ω)}
    {M : T → Ω → ℝ} (hM : Martingale M 𝓕 μ) (τ : ℕ → T) (hτ : Monotone τ) :
    Martingale (fun n ↦ M (τ n)) (sampledFiltration 𝓕 τ hτ) μ :=
  ⟨fun n ↦ hM.stronglyMeasurable (τ n), fun _ _ hij ↦ hM.condExp_ae_eq (hτ hij)⟩

/-- Increasing enumeration of a nonempty finite set, held constant after its last member. -/
def finiteTimes (I : Finset T) (hne : I.Nonempty) (n : ℕ) : T :=
  I.orderEmbOfFin rfl ⟨min n (I.card - 1), lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt (Finset.card_pos.mpr hne) (by omega))⟩

/-- The finite deterministic time enumeration is nondecreasing. -/
theorem monotone_finiteTimes (I : Finset T) (hne : I.Nonempty) :
    Monotone (finiteTimes I hne) := by
  intro i j hij
  apply (I.orderEmbOfFin rfl).monotone
  exact min_le_min hij le_rfl

/-- A finite nonempty time set is exactly the range before the held-constant endpoint. -/
theorem mem_finiteTimes_iff (I : Finset T) (hne : I.Nonempty) (t : T) :
    t ∈ I ↔ ∃ n ≤ I.card - 1, finiteTimes I hne n = t := by
  constructor
  · intro ht
    have hr : t ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact ht
    obtain ⟨i, hi⟩ := hr
    refine ⟨i.val, Nat.le_sub_one_of_lt i.isLt, ?_⟩
    simp only [finiteTimes, min_eq_left (Nat.le_sub_one_of_lt i.isLt)]
    exact hi
  · rintro ⟨n, hn, rfl⟩
    exact Finset.orderEmbOfFin_mem I rfl _

/-- A closed real martingale satisfies a weak maximal estimate on every finite
set of times, independently of how those times were originally enumerated. -/
theorem closed_maximal_finite [IsFiniteMeasure μ]
    {𝓕 : Filtration T (inferInstance : MeasurableSpace Ω)} {M : T → Ω → ℝ}
    (hM : Martingale M 𝓕 μ) (X : Ω → ℝ) (_hX : Integrable X μ)
    (hclosed : ∀ t, M t =ᵐ[μ] μ[X | 𝓕 t]) (I : Finset T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ t ∈ I, (ε : ℝ) ≤ |M t ω|} ≤
      ENNReal.ofReal (∫ ω, |X ω| ∂μ) := by
  classical
  by_cases hne : I.Nonempty
  · have hm := maximal_abs_le (martingale_sampled hM (finiteTimes I hne)
      (monotone_finiteTimes I hne)) ε (I.card - 1)
    have he : {ω | ∃ k ≤ I.card - 1, (ε : ℝ) ≤ |M (finiteTimes I hne k) ω|} =
        {ω | ∃ t ∈ I, (ε : ℝ) ≤ |M t ω|} := by
      ext ω
      constructor
      · rintro ⟨k, hk, hkm⟩
        exact ⟨finiteTimes I hne k, (mem_finiteTimes_iff I hne _).mpr ⟨k, hk, rfl⟩, hkm⟩
      · rintro ⟨t, ht, htm⟩
        obtain ⟨k, hk, rfl⟩ := (mem_finiteTimes_iff I hne t).mp ht
        exact ⟨k, hk, htm⟩
    rw [he] at hm
    apply hm.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ∫ ω, |μ[X | 𝓕 (finiteTimes I hne (I.card - 1))] ω| ∂μ :=
        integral_congr_ae ((hclosed _).fun_comp abs)
      _ ≤ _ := integral_abs_condExp_le X
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- A closed martingale satisfies the same maximal estimate on any countable
set of deterministic times. Finite subsets are genuinely sorted before applying Doob. -/
theorem closed_maximal_countable [IsFiniteMeasure μ]
    {𝓕 : Filtration T (inferInstance : MeasurableSpace Ω)} {M : T → Ω → ℝ}
    (hM : Martingale M 𝓕 μ) (X : Ω → ℝ) (hX : Integrable X μ)
    (hclosed : ∀ t, M t =ᵐ[μ] μ[X | 𝓕 t]) (D : ℕ → T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ n : ℕ, (ε : ℝ) ≤ |M (D n) ω|} ≤
      ENNReal.ofReal (∫ ω, |X ω| ∂μ) := by
  classical
  let I (n : ℕ) : Finset T := (Finset.range (n + 1)).image D
  let A (n : ℕ) : Set Ω := {ω | ∃ t ∈ I n, (ε : ℝ) ≤ |M t ω|}
  have hmono : Monotone A := by
    intro n m hnm ω hω
    obtain ⟨t, ht, hbound⟩ := hω
    refine ⟨t, ?_, hbound⟩
    exact (Finset.image_subset_image (Finset.range_mono (by omega))) ht
  have he : {ω | ∃ n : ℕ, (ε : ℝ) ≤ |M (D n) ω|} = ⋃ n, A n := by
    ext ω
    constructor
    · rintro ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n, D n, Finset.mem_image.mpr ⟨n, by simp, rfl⟩, hn⟩
    · intro hω
      obtain ⟨n, t, ht, hb⟩ := mem_iUnion.mp hω
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨k, hb⟩
  rw [he, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le (fun n ↦ closed_maximal_finite hM X hX hclosed (I n) ε)

/-- Summably fast closed-martingale errors are eventually uniformly small on
any countable time family, on one common full-measure sample event. -/
theorem ae_eventually_small_countable [IsFiniteMeasure μ]
    {𝓕 : Filtration T (inferInstance : MeasurableSpace Ω)}
    (M : ℕ → T → Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hM : ∀ n, Martingale (M n) 𝓕 μ) (hX : ∀ n, Integrable (X n) μ)
    (hclosed : ∀ n t, M n t =ᵐ[μ] μ[X n | 𝓕 t])
    (hfast : ∀ n, ENNReal.ofReal (∫ ω, |X n ω| ∂μ) ≤
      ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2) (D : ℕ → T) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ k : ℕ,
      |M n (D k) ω| < (((2⁻¹ : ℝ≥0) ^ n) : ℝ) := by
  let A (n : ℕ) : Set Ω := {ω | ∃ k : ℕ,
    (((2⁻¹ : ℝ≥0) ^ n) : ℝ) ≤ |M n (D k) ω|}
  have hprob n : μ (A n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    apply (ENNReal.mul_le_mul_iff_right (a := (2⁻¹ : ℝ≥0∞) ^ n)
      (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num))) (by finiteness)).mp
    calc
      _ ≤ ENNReal.ofReal (∫ ω, |X n ω| ∂μ) := by
        simpa [A, NNReal.coe_pow, ENNReal.inv_pow] using
          closed_maximal_countable (hM n) (X n) (hX n) (hclosed n) D ((2⁻¹ : ℝ≥0) ^ n)
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 := hfast n
      _ = _ := pow_two _
  have hsum : (∑' n, μ (A n)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (tsum_le_tsum hprob)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  intro k
  exact lt_of_not_ge (fun h ↦ hn ⟨k, h⟩)

section ContinuousLimits

variable [TopologicalSpace T]

omit [LinearOrder T] in
/-- Bounds on a dense deterministic time family extend to every time for
continuous paths. This is a deterministic step on the common full-measure event. -/
theorem abs_le_of_dense (D : ℕ → T) (hD : DenseRange D) (g : T → ℝ)
    (hg : Continuous g) (c : ℝ) (hbound : ∀ k, |g (D k)| ≤ c) (t : T) : |g t| ≤ c :=
  hD.induction_on t (isClosed_le (continuous_abs.comp hg) continuous_const) hbound

omit [LinearOrder T] in
/-- Continuous paths with eventually geometric uniform successive differences
have an actual continuous uniform limit. No limit-continuity premise is assumed. -/
theorem exists_continuous_uniform_limit (g : ℕ → T → ℝ)
    (hg : ∀ n, Continuous (g n))
    (hfast : ∀ᶠ n in atTop, ∀ t, |g (n + 1) t - g n t| ≤ (2⁻¹ : ℝ) ^ n) :
    ∃ u : T → ℝ, Continuous u ∧ TendstoUniformly g u atTop := by
  let d (n : ℕ) (t : T) := g (n + 1) t - g n t
  have hsum : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hd : ∀ᶠ n in atTop, ∀ t ∈ (univ : Set T), ‖d n t‖ ≤ (2⁻¹ : ℝ) ^ n := by
    filter_upwards [hfast] with n hn
    intro t _
    simpa only [d, Real.norm_eq_abs] using hn t
  have hu := tendstoUniformlyOn_tsum_nat_eventually hsum hd
  have hu' : TendstoUniformly (fun N t ↦ ∑ n ∈ Finset.range N, d n t)
      (fun t ↦ ∑' n, d n t) atTop := tendstoUniformlyOn_univ.mp hu
  have hcont : Continuous (fun t ↦ ∑' n, d n t) :=
    hu'.continuous (Frequently.of_forall (fun N ↦
      continuous_finsetSum (Finset.range N) (fun n _ ↦ (hg (n + 1)).sub (hg n))))
  refine ⟨fun t ↦ g 0 t + ∑' n, d n t, (hg 0).add hcont, ?_⟩
  have hc : TendstoUniformly (fun _ : ℕ ↦ g 0) (g 0) atTop := by
    intro u hu
    exact Eventually.of_forall (fun _ t ↦ refl_mem_uniformity hu)
  have hfull := hc.add hu'
  convert hfull using 1
  funext N t
  change g N t = g 0 t + ∑ n ∈ Finset.range N, (g (n + 1) t - g n t)
  exact Finset.eq_sum_range_sub (fun n ↦ g n t) N

/-- Continuous closed-martingale approximants with actual summably fast
terminal differences converge uniformly in time to continuous paths on a common
full-measure sample event. The limiting path is constructed, not assumed. -/
theorem ae_exists_continuous_uniform_limit [IsFiniteMeasure μ]
    {𝓕 : Filtration T (inferInstance : MeasurableSpace Ω)}
    (g : ℕ → T → Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hg : ∀ n ω, Continuous (fun t ↦ g n t ω))
    (hM : ∀ n, Martingale (fun t ω ↦ g (n + 1) t ω - g n t ω) 𝓕 μ)
    (hX : ∀ n, Integrable (X n) μ)
    (hclosed : ∀ n t, (fun ω ↦ g (n + 1) t ω - g n t ω) =ᵐ[μ] μ[X n | 𝓕 t])
    (hfast : ∀ n, ENNReal.ofReal (∫ ω, |X n ω| ∂μ) ≤
      ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2) (D : ℕ → T) (hD : DenseRange D) :
    ∀ᵐ ω ∂μ, ∃ u : T → ℝ, Continuous u ∧
      TendstoUniformly (fun n t ↦ g n t ω) u atTop := by
  filter_upwards [ae_eventually_small_countable
    (fun n t ω ↦ g (n + 1) t ω - g n t ω) X hM hX hclosed hfast D] with ω hω
  apply exists_continuous_uniform_limit (fun n t ↦ g n t ω) (fun n ↦ hg n ω)
  filter_upwards [hω] with n hn
  intro t
  apply abs_le_of_dense D hD (fun t ↦ g (n + 1) t ω - g n t ω)
    ((hg (n + 1) ω).sub (hg n ω)) ((2⁻¹ : ℝ) ^ n)
  intro k
  simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using (hn k).le

/-- The countably described common sample event on which all sufficiently late
successive differences are small on the dense time family. -/
def good (g : ℕ → T → Ω → ℝ) (D : ℕ → T) : Set Ω :=
  {ω | ∀ᶠ n in atTop, ∀ k : ℕ,
    |g (n + 1) (D k) ω - g n (D k) ω| < (((2⁻¹ : ℝ≥0) ^ n) : ℝ)}

omit [LinearOrder T] [TopologicalSpace T] in
/-- The common good event is measurable, since it uses only countably many
sample coordinates and countably many approximation indices. -/
theorem measurableSet_good [MeasurableSpace T]
    (g : ℕ → T → Ω → ℝ) (D : ℕ → T)
    (hg : ∀ n, Measurable (Function.uncurry (g n))) : MeasurableSet (good g D) := by
  simp only [good, eventually_atTop, ofPred_exists, ofPred_forall]
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro k
  have hm : Measurable (fun ω : Ω ↦ (D k, ω)) := measurable_prodMk_left
  have h : Measurable (fun ω : Ω ↦ ‖g (n + 1) (D k) ω - g n (D k) ω‖) :=
    (((hg (n + 1)).comp hm).sub ((hg n).comp hm)).norm
  simpa only [Real.norm_eq_abs] using
    measurableSet_lt h (measurable_const : Measurable (fun _ : Ω ↦
      (((2⁻¹ : ℝ≥0) ^ n) : ℝ)))

/-- The actual selected limit, set to zero outside the common good sample event. -/
def version (g : ℕ → T → Ω → ℝ) (D : ℕ → T) : T → Ω → ℝ :=
  fun t ω ↦ if ω ∈ good g D then limUnder atTop (fun n ↦ g n t ω) else 0

omit [LinearOrder T] [TopologicalSpace T] in
/-- The selected version is jointly measurable when the approximants are. -/
theorem measurable_version [MeasurableSpace T]
    (g : ℕ → T → Ω → ℝ) (D : ℕ → T)
    (hg : ∀ n, Measurable (Function.uncurry (g n))) :
    Measurable (Function.uncurry (version g D)) := by
  have hl : StronglyMeasurable (fun p : T × Ω ↦ limUnder atTop (fun n ↦ g n p.1 p.2)) :=
    StronglyMeasurable.limUnder (fun n ↦ (hg n).stronglyMeasurable)
  have hgood : MeasurableSet {p : T × Ω | p.2 ∈ good g D} :=
    (measurableSet_good g D hg).preimage measurable_snd
  change Measurable ({p : T × Ω | p.2 ∈ good g D}.indicator
    (fun p ↦ limUnder atTop (fun n ↦ g n p.1 p.2)))
  exact hl.measurable.indicator hgood

omit [MeasurableSpace Ω] [LinearOrder T] in
/-- The common good event supplies actual continuous paths for the selected limit,
including the explicit zero-path repair outside that event. -/
theorem continuous_version (g : ℕ → T → Ω → ℝ) (D : ℕ → T) (hD : DenseRange D)
    (hg : ∀ n ω, Continuous (fun t ↦ g n t ω)) (ω : Ω) :
    Continuous (fun t ↦ version g D t ω) := by
  by_cases hω : ω ∈ good g D
  · obtain ⟨u, hu, hlim⟩ := exists_continuous_uniform_limit
      (fun n t ↦ g n t ω) (fun n ↦ hg n ω) (by
        filter_upwards [hω] with n hn
        intro t
        apply abs_le_of_dense D hD (fun t ↦ g (n + 1) t ω - g n t ω)
          ((hg (n + 1) ω).sub (hg n ω)) ((2⁻¹ : ℝ) ^ n)
        intro k
        simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using (hn k).le)
    have he : (fun t ↦ version g D t ω) = u := by
      funext t
      simp only [version, ite_eq_left hω]
      exact (hlim.tendsto_at t).limUnder_eq
    rw [he]
    exact hu
  · have he : (fun t ↦ version g D t ω) = fun _ ↦ (0 : ℝ) := by
      funext t
      simp [version, hω]
    rw [he]
    exact continuous_const

/-- The constructed jointly measurable continuous version is the uniform path limit
on a single full-measure sample event, proved by the actual weak maximal bound and BC. -/
theorem ae_tendstoUniformly_version [IsFiniteMeasure μ]
    {𝓕 : Filtration T (inferInstance : MeasurableSpace Ω)}
    (g : ℕ → T → Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hg : ∀ n ω, Continuous (fun t ↦ g n t ω))
    (hM : ∀ n, Martingale (fun t ω ↦ g (n + 1) t ω - g n t ω) 𝓕 μ)
    (hX : ∀ n, Integrable (X n) μ)
    (hclosed : ∀ n t, (fun ω ↦ g (n + 1) t ω - g n t ω) =ᵐ[μ] μ[X n | 𝓕 t])
    (hfast : ∀ n, ENNReal.ofReal (∫ ω, |X n ω| ∂μ) ≤
      ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2) (D : ℕ → T) (hD : DenseRange D) :
    ∀ᵐ ω ∂μ, TendstoUniformly (fun n t ↦ g n t ω) (fun t ↦ version g D t ω) atTop := by
  filter_upwards [ae_eventually_small_countable
    (fun n t ω ↦ g (n + 1) t ω - g n t ω) X hM hX hclosed hfast D] with ω hω
  obtain ⟨u, hu, hlim⟩ := exists_continuous_uniform_limit
    (fun n t ↦ g n t ω) (fun n ↦ hg n ω) (by
      filter_upwards [hω] with n hn
      intro t
      apply abs_le_of_dense D hD (fun t ↦ g (n + 1) t ω - g n t ω)
        ((hg (n + 1) ω).sub (hg n ω)) ((2⁻¹ : ℝ) ^ n)
      intro k
      simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using (hn k).le)
  have hgood : ω ∈ good g D := hω
  have he : (fun t ↦ version g D t ω) = u := by
    funext t
    simp only [version, ite_eq_left hgood]
    exact (hlim.tendsto_at t).limUnder_eq
  rw [he]
  exact hlim

/-- If the continuous approximants converge in measure at a fixed time, the actual
selected continuous version represents that same fixed-time equivalence class. -/
theorem version_ae_eq_of_tendstoInMeasure [MeasurableSpace T] [IsFiniteMeasure μ]
    {𝓕 : Filtration T (inferInstance : MeasurableSpace Ω)}
    (g : ℕ → T → Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hg : ∀ n ω, Continuous (fun t ↦ g n t ω))
    (hgmeas : ∀ n, Measurable (Function.uncurry (g n)))
    (hM : ∀ n, Martingale (fun t ω ↦ g (n + 1) t ω - g n t ω) 𝓕 μ)
    (hX : ∀ n, Integrable (X n) μ)
    (hclosed : ∀ n t, (fun ω ↦ g (n + 1) t ω - g n t ω) =ᵐ[μ] μ[X n | 𝓕 t])
    (hfast : ∀ n, ENNReal.ofReal (∫ ω, |X n ω| ∂μ) ≤
      ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2) (D : ℕ → T) (hD : DenseRange D)
    (t : T) (M : Ω → ℝ) (hlim : TendstoInMeasure μ (fun n ↦ g n t) atTop M) :
    version g D t =ᵐ[μ] M := by
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n t ω) atTop (𝓝 (version g D t ω)) := by
    filter_upwards [ae_tendstoUniformly_version g X hg hM hX hclosed hfast D hD] with ω hω
    exact hω.tendsto_at t
  have hm : ∀ n, AEStronglyMeasurable (g n t) μ := by
    intro n
    exact ((hgmeas n).comp (measurable_prodMk_left :
      Measurable (fun ω : Ω ↦ (t, ω)))).aestronglyMeasurable
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae hm hae) hlim

end ContinuousLimits

end PAM.ContinuousMartingaleLimit
