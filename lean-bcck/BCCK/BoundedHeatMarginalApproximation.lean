module
public import BCCK.WhiteOccupationSectionError
public import BCCK.HeatBoundedProfileSemigroup

/-! # Original heat approximation of bounded Borel tests on positive diffusion marginals -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace BCCK.BoundedHeatMarginalApproximation

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (Q : Measure A) [IsProbabilityMeasure Q]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (x : X) (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ E : Set X, MeasurableSet E →
    Q.real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
local notation "H" => HeatInitialProfile.value μ p
local notation "F" => fun n : ℕ ↦ Set.indicator (spanningSets μ n) f
local notation "I" => fun n : ℕ ↦ Set.indicator (spanningSets μ n)ᶜ (fun _ : X ↦ (1:ℝ))

omit [MetricSpace X] in
private theorem measurable_tail (n : ℕ) : Measurable (I n) :=
  measurable_const.indicator ((measurableSet_spanningSets μ n).compl)

omit [MetricSpace X] in
private theorem tail_nonneg (n : ℕ) (y : X) : 0 ≤ I n y := by
  by_cases h : y ∈ (spanningSets μ n)ᶜ <;> simp [h]

omit [MetricSpace X] in
private theorem norm_tail_le (n : ℕ) (y : X) : ‖I n y‖ ≤ 1 := by
  by_cases h : y ∈ (spanningSets μ n)ᶜ <;> simp [h]

include hp heat in
private theorem tail_tendsto_time (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun ε : ℝ≥0 ↦ H (I n) (t+ε) x) (𝓝[>] 0) (𝓝 (H (I n) t x)) :=
  HeatBoundedProfileSemigroup.add_tendsto μ p heat (I n) (measurable_tail μ n)
    1 (norm_tail_le μ n) hp t ht x

include heat in
omit [MetricSpace X] in
private theorem tail_tendsto_cutoff (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ H (I n) t x) atTop (𝓝 0) := by
  have he (n : ℕ) : H (I n) t x = ∫ y, p t x y * I n y ∂μ := by
    rw [HeatInitialProfile.value,ite_eq_left ht,HeatSpatialSmoothing.average]
  simp_rw [he]
  have ht' : Tendsto (fun n : ℕ ↦ ∫ y, p t x y*I n y ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (p t x)
    · exact Eventually.of_forall (fun n ↦ ((heat.measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        (measurable_tail μ n)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n ↦ Eventually.of_forall (fun y ↦ by
        rw [norm_mul,Real.norm_of_nonneg (heat.nonneg t ht x y)]
        exact (mul_le_mul_of_nonneg_left (norm_tail_le μ n y) (heat.nonneg t ht x y)).trans_eq (mul_one _)))
    · exact HeatL2Operator.integrable_kernel_row μ (p t) (heat.mass t ht) x
    · apply Eventually.of_forall
      intro y
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_spanningSets μ y] with n hn
      have hn' : y ∉ (spanningSets μ n)ᶜ := fun hh ↦ hh hn
      simp only [indicator_of_notMem hn',mul_zero]
  simpa only [integral_zero] using ht'

include hf hb in
omit [MetricSpace X] in
private theorem cutoff_memLp (n : ℕ) : MemLp (F n) 2 μ := by
  have hs := measurableSet_spanningSets μ n
  let : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
    isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ n).ne
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
    (MemLp.of_bound hf.aestronglyMeasurable M (ae_of_all _ hb))

include heat hf hb in
omit [MetricSpace X] in
private theorem heat_sub_cutoff (n : ℕ) (t : ℝ) (ht : 0 < t) (y : X) :
    ‖H f t y-H (F n) t y‖ ≤ M*H (I n) t y := by
  have hf' : MemLp f ⊤ μ := memLp_top_of_bound hf.aestronglyMeasurable M (ae_of_all μ hb)
  have hFn : MemLp (F n) ⊤ μ := hf'.indicator (measurableSet_spanningSets μ n).nullMeasurableSet
  have hIn : MemLp (I n) ⊤ μ := memLp_top_of_bound (measurable_tail μ n).aestronglyMeasurable
    1 (ae_of_all μ (norm_tail_le μ n))
  simp only [HeatInitialProfile.value,ite_eq_left ht,HeatSpatialSmoothing.average]
  rw [← integral_sub (HeatInitialProfile.integrable μ p heat.mass f hf' t ht y)
    (HeatInitialProfile.integrable μ p heat.mass (F n) hFn t ht y),← integral_const_mul]
  have hi := (HeatInitialProfile.integrable μ p heat.mass (I n) hIn t ht y).const_mul M
  apply norm_integral_le_of_norm_le hi
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ spanningSets μ n
  · have hZ : z ∉ (spanningSets μ n)ᶜ := fun h ↦ h hz
    simp only [indicator_of_mem hz,indicator_of_notMem hZ,sub_self,norm_zero,mul_zero,le_refl]
  · have hz' : z ∈ (spanningSets μ n)ᶜ := hz
    simp only [indicator_of_mem hz',indicator_of_notMem hz,mul_zero,mul_one,sub_zero,norm_mul,
      Real.norm_of_nonneg (heat.nonneg t ht y z)]
    calc
      _ ≤ p t y z*M := mul_le_mul_of_nonneg_left (hb z) (heat.nonneg t ht y z)
      _ = _ := mul_comm _ _

include hB hlaw heat in
omit [MetricSpace X] in
private theorem tail_expectation (n : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    (∫ a, I n (B t a) ∂Q) = H (I n) t x := by
  rw [HeatInitialProfile.value,ite_eq_left (NNReal.coe_pos.mpr ht),HeatSpatialSmoothing.average]
  exact HeatTransitionExpectation.expectation μ Q (B t)
    (hB.comp (measurable_const.prodMk measurable_id)) (p t)
    (heat.measurable.comp (measurable_const.prodMk measurable_id))
    (heat.nonneg t ht) x (hlaw t ht) (I n) (measurable_tail μ n)

include hB hlaw heat in
omit [MetricSpace X] in
private theorem earlier_heat_tail (n : ℕ) (t ε : ℝ≥0) (ht : 0 < t) (hε : 0 < ε) :
    (∫ a, H (I n) ε (B t a) ∂Q) = H (I n) ((t:ℝ)+ε) x := by
  have hm : Measurable (H (I n) ε) := (HeatInitialProfile.measurable_value μ p heat.measurable
    (I n) (measurable_tail μ n)).comp (measurable_const.prodMk measurable_id)
  have he := HeatTransitionExpectation.expectation μ Q (B t)
    (hB.comp (measurable_const.prodMk measurable_id)) (p t)
    (heat.measurable.comp (measurable_const.prodMk measurable_id))
    (heat.nonneg t ht) x (hlaw t ht) (H (I n) ε) hm
  rw [he]
  have hcomp := HeatBoundedProfileSemigroup.compose μ p heat (I n) (measurable_tail μ n)
    1 (tail_nonneg μ n) (norm_tail_le μ n) t ε ht hε x
  simpa only [HeatInitialProfile.value,ite_eq_left (NNReal.coe_pos.mpr ht),
    HeatSpatialSmoothing.average] using hcomp

include heat s hp hB hlaw hf hM hb in
/-- Every bounded Borel spatial test has vanishing absolute heat error against
the genuine positive-time diffusion marginal on the original probability space. -/
theorem tendsto_average (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun ε : ℝ≥0 ↦ ∫ a, ‖H f ε (B t a)-f (B t a)‖ ∂Q) (𝓝[>] 0) (𝓝 0) := by
  let J := fun (g : X → ℝ) (ε : ℝ≥0) (a : A) ↦ ‖H g ε (B t a)-g (B t a)‖
  have hB' : Measurable (B t) := hB.comp (measurable_const.prodMk measurable_id)
  have hBound (g : X → ℝ) (h : ∀ y, ‖g y‖ ≤ M) (ε : ℝ≥0) (hε : 0 < ε) (a : A) :
      J g ε a ≤ M+M :=
    (norm_sub_le _ _).trans (add_le_add
      (HeatBoundedProfileSemigroup.norm_le μ p heat g M h ε hε _) (h _))
  have hJi (g : X → ℝ) (hm : Measurable g) (hb' : ∀ y, ‖g y‖ ≤ M)
      (ε : ℝ≥0) (hε : 0 < ε) : Integrable (J g ε) Q := by
    have hH : Measurable (fun a ↦ H g ε (B t a)) :=
      (HeatInitialProfile.measurable_value μ p heat.measurable g hm).comp
        (measurable_const.prodMk hB')
    exact Integrable.of_bound (hH.sub (hm.comp hB')).norm.aestronglyMeasurable (M+M)
      (Eventually.of_forall (fun a ↦ by simpa only [J,norm_norm] using hBound g hb' ε hε a))
  have hE (n : ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
      (∫ a, J f ε a ∂Q) ≤ (∫ a, J (F n) ε a ∂Q) +
        M*H (I n) ((t:ℝ)+ε) x+M*H (I n) t x := by
    have hI : Integrable (fun a ↦ I n (B t a)) Q :=
      Integrable.of_bound ((measurable_tail μ n).comp hB').aestronglyMeasurable 1
        (Eventually.of_forall (fun a ↦ norm_tail_le μ n _))
    have hHI : Integrable (fun a ↦ H (I n) ε (B t a)) Q :=
      Integrable.of_bound ((HeatInitialProfile.measurable_value μ p heat.measurable (I n)
        (measurable_tail μ n)).comp (measurable_const.prodMk hB')).aestronglyMeasurable 1
        (Eventually.of_forall (fun a ↦ HeatBoundedProfileSemigroup.norm_le μ p heat
          (I n) 1 (norm_tail_le μ n) ε hε _))
    have hF : Measurable (F n) := hf.indicator (measurableSet_spanningSets μ n)
    have hn (y : X) : ‖F n y‖ ≤ M := by
      by_cases hy : y ∈ spanningSets μ n
      · simpa only [indicator_of_mem hy] using hb y
      · simpa only [indicator_of_notMem hy,norm_zero] using hM
    have he (y : X) : ‖F n y-f y‖ ≤ M*I n y := by
      by_cases hy : y ∈ spanningSets μ n
      · have hy' : y ∉ (spanningSets μ n)ᶜ := fun h ↦ h hy
        simp only [indicator_of_mem hy,indicator_of_notMem hy',sub_self,norm_zero,mul_zero,le_refl]
      · have hy' : y ∈ (spanningSets μ n)ᶜ := hy
        simpa only [indicator_of_mem hy',indicator_of_notMem hy,zero_sub,norm_neg,mul_one] using hb y
    have hh := integral_mono (hJi f hf hb ε hε)
      (((hJi (F n) hF hn ε hε).add (hHI.const_mul M)).add (hI.const_mul M))
      (fun a ↦ by
        let y := B t a
        change ‖H f ε y-f y‖ ≤ ‖H (F n) ε y-F n y‖+M*H (I n) ε y+M*I n y
        have h₁ := heat_sub_cutoff μ p heat f hf M hb n ε hε y
        have h₂ := he y
        have heq : H f ε y-f y =
            (H f ε y-H (F n) ε y)+(H (F n) ε y-F n y)+(F n y-f y) := by ring
        rw [heq]
        let g := H f ε y-H (F n) ε y
        let h := H (F n) ε y-F n y
        let j := F n y-f y
        change ‖g+h+j‖ ≤ ‖h‖+M*H (I n) ε y+M*I n y
        calc
          _ ≤ ‖g+h‖+‖j‖ := norm_add_le _ _
          _ ≤ (‖g‖+‖h‖)+‖j‖ := add_le_add (norm_add_le g h) le_rfl
          _ ≤ M*H (I n) ε y+‖h‖+M*I n y :=
            add_le_add (add_le_add h₁ le_rfl) h₂
          _ = _ := by ring)
    rw [integral_add' ((hJi (F n) hF hn ε hε).add (hHI.const_mul M)) (hI.const_mul M),
      integral_add' (hJi (F n) hF hn ε hε) (hHI.const_mul M),integral_const_mul,integral_const_mul,
      earlier_heat_tail μ p heat Q B hB x hlaw n t ε ht hε,
      tail_expectation μ p heat Q B hB x hlaw n t ht] at hh
    exact hh
  apply Metric.tendsto_nhds.mpr
  intro a ha
  have hCut := (tail_tendsto_cutoff μ p heat x t ht).const_mul M
  simp only [mul_zero] at hCut
  obtain ⟨n,hsmall⟩ := (hCut.eventually (eventually_lt_nhds (show 0 < a/4 by linarith))).exists
  have hm : Measurable (F n) := hf.indicator (measurableSet_spanningSets μ n)
  have h0 := WhiteOccupationSectionError.tendsto_average μ p heat s Q B hB x hlaw
    (F n) hm (cutoff_memLp μ f hf M hb n) t ht
  have h1 := (tail_tendsto_time μ p heat hp x n t ht).const_mul M
  filter_upwards [self_mem_nhdsWithin, h0.eventually (eventually_lt_nhds (show 0 < a/4 by linarith)),
    h1.eventually (eventually_lt_nhds (show M*H (I n) t x < a/4 from hsmall))]
    with ε hε hu hv
  change dist (∫ b, J f ε b ∂Q) 0 < a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  have hp := hE n ε hε
  change (∫ b, J f ε b ∂Q) ≤ _ at hp
  have hu' : (∫ b, J (F n) ε b ∂Q) < a/4 := by simpa only [J,Real.norm_eq_abs] using hu
  linarith
end BCCK.BoundedHeatMarginalApproximation
