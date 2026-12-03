module
public import BCCK.IndependentSigmaConditional
public import BCCK.MiddleKernelJensen

/-! True conditional expectations for two independently sampled original interval kernels. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentKernelConditional

variable {X Ω : Type*} [mX : MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  {m₀ m₁ : MeasurableSpace Ω} (h₀ : m₀ ≤ mΩ) (h₁ : m₁ ≤ mΩ)
  (hi : Indep m₀ m₁ P)
  (K₀ K₁ : (X × X) × Ω → ℝ≥0∞)
  (hK₀ : @Measurable _ _ ((mX.prod mX).prod m₀) _ K₀)
  (hK₁ : @Measurable _ _ ((mX.prod mX).prod m₁) _ K₁)
  (f : X → ℝ≥0∞) (hf : Measurable f) (x : X)

local notation "V" => NonnegativeKernelOperator.apply μ K₀ f
local notation "A" => ConditionalSpatialMoments.average μ K₁ x V
local notation "H" => fun (k : X → ℝ≥0∞) a ↦ ∫⁻ z, k z * V (z,a) ∂μ

include hK₀ hK₁ hf in
omit mΩ in
theorem measurable_split_average :
    @Measurable _ _ (m₀.prod m₁) _ A :=
  @ConditionalSpatialMoments.measurable_average X Ω Ω mX m₀ m₁ μ _ K₁ hK₁ x V
    (@NonnegativeKernelOperator.measurable_apply X Ω mX m₀ μ _ K₀ hK₀ f hf)

include h₀ h₁ hK₀ hK₁ hf in
theorem measurable_split_diagonal : @Measurable _ _ mΩ _ (fun a ↦ A (a,a)) := by
  let : MeasurableSpace Ω := mΩ
  exact (measurable_split_average μ K₀ K₁ hK₀ hK₁ f hf x).comp
    ((measurable_id'' h₀).prodMk (measurable_id'' h₁))

include h₁ hK₀ hK₁ hf in
theorem second_mean_eq (k : X → ℝ≥0∞)
    (hk : ∀ z, (∫⁻ b, K₁ ((x,z),b) ∂P) = k z) (a : Ω) :
    (∫⁻ b, A (a,b) ∂P) = H k a := by
  let : MeasurableSpace Ω := mΩ
  have hK₁a : Measurable K₁ := hK₁.mono (MeasurableSpace.prod_mono le_rfl h₁) le_rfl
  have hV : @Measurable _ _ (mX.prod m₀) _ V :=
    @NonnegativeKernelOperator.measurable_apply X Ω mX m₀ μ _ K₀ hK₀ f hf
  exact NonnegativeKernelOperator.mean μ P K₁ hK₁a (fun _ ↦ k) x hk (fun z ↦ V (z,a))
    (hV.comp (measurable_id.prodMk measurable_const))

include h₀ h₁ hi hK₀ hK₁ hf in
/-- Conditional expectation in the first interval replaces the second by its heat mean. -/
theorem condExp_second_of_first (k : X → ℝ≥0∞)
    (hk : ∀ z, (∫⁻ b, K₁ ((x,z),b) ∂P) = k z)
    (hfin : (∫⁻ a, A (a,a) ∂P) ≠ ⊤) :
    P[fun a ↦ (A (a,a)).toReal | m₀] =ᵐ[P] fun a ↦ (H k a).toReal := by
  let : MeasurableSpace Ω := mΩ
  have h := IndependentSigmaConditional.condExp_diag P h₀ h₁ hi A
    (measurable_split_average μ K₀ K₁ hK₀ hK₁ f hf x) hfin
  exact h.trans (ae_of_all _ (fun a ↦ congrArg ENNReal.toReal
    (second_mean_eq μ P h₁ K₀ K₁ hK₀ hK₁ f hf x k hk a)))

include h₀ h₁ hi hK₀ hK₁ hf in
/-- Conditional expectation in the second interval replaces the first by its heat mean. -/
theorem condExp_first_of_second (k : X → X → ℝ≥0∞)
    (hk : ∀ z y, (∫⁻ b, K₀ ((z,y),b) ∂P) = k z y)
    (hfin : (∫⁻ a, A (a,a) ∂P) ≠ ⊤) :
    P[fun a ↦ (A (a,a)).toReal | m₁] =ᵐ[P]
      fun a ↦ (NonnegativeKernelOperator.apply μ K₁ (fun z ↦ ∫⁻ y, k z y * f y ∂μ) (x,a)).toReal := by
  let : MeasurableSpace Ω := mΩ
  let g : X × Ω → ℝ≥0∞ := fun q ↦ K₁ ((x,q.1),q.2)
  let v : X × Ω → ℝ≥0∞ := fun q ↦ f q.1
  let N := MiddleKernelJensen.nested μ K₀ g v
  have hK₀a : Measurable K₀ := hK₀.mono (MeasurableSpace.prod_mono le_rfl h₀) le_rfl
  have hg : @Measurable _ _ (mX.prod m₁) _ g := hK₁.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hga : Measurable g := hg.mono (MeasurableSpace.prod_mono le_rfl h₁) le_rfl
  have hv : @Measurable _ _ (mX.prod m₁) _ v := hf.comp measurable_fst
  have hva : Measurable v := hf.comp measurable_fst
  have hN : @Measurable _ _ (m₁.prod m₀) _ N :=
    @MiddleKernelJensen.measurable_nested X Ω Ω mX m₁ m₀ μ _ K₀ hK₀ g v hg hv
  have h := IndependentSigmaConditional.condExp_diag P h₁ h₀ hi.symm N hN hfin
  refine h.trans (ae_of_all _ (fun a ↦ ?_))
  exact congrArg ENNReal.toReal
    (MiddleKernelJensen.mean μ P K₀ hK₀a g v hga hva k hk a)

include h₀ h₁ hi hK₀ hK₁ hf in
/-- True conditional moment on the first interval, sampling only the second. -/
theorem condExp_second_power (q : ℝ) (hfin : (∫⁻ a, A (a,a)^q ∂P) ≠ ⊤) :
    P[fun a ↦ (A (a,a)).toReal^q | m₀] =ᵐ[P]
      fun a ↦ (∫⁻ b, A (a,b)^q ∂P).toReal := by
  let : MeasurableSpace Ω := mΩ
  simpa only [ENNReal.toReal_rpow] using
    (IndependentSigmaConditional.condExp_diag P h₀ h₁ hi (fun w ↦ A w ^ q)
      ((measurable_split_average μ K₀ K₁ hK₀ hK₁ f hf x).pow_const q) hfin)

include h₀ h₁ hi hK₀ hK₁ hf in
/-- The pointwise conditional Jensen input for the actual independent split. -/
theorem conditional_jensen_second (k : X → ℝ≥0∞)
    (hk : ∀ z, (∫⁻ b, K₁ ((x,z),b) ∂P) = k z) (q : ℝ) (hq : 1 ≤ q)
    (hfin : (∫⁻ a, A (a,a)^q ∂P) ≠ ⊤) :
    (fun a ↦ (H k a).toReal^q) ≤ᵐ[P] P[fun a ↦ (A (a,a)).toReal^q | m₀] := by
  let : MeasurableSpace Ω := mΩ
  have hm := (measurable_split_average μ K₀ K₁ hK₀ hK₁ f hf x).pow_const q
  have hm₀ := (IndependentSigmaConditional.measurable_rightMean P h₁ _ hm).mono h₀ le_rfl
  have hfin' : (∫⁻ a, ∫⁻ b, A (a,b)^q ∂P ∂P) ≠ ⊤ := by
    rwa [IndependentSigmaConditional.lintegral_rightMean P h₀ h₁ hi _ hm]
  have hAa : Measurable A :=
    (measurable_split_average μ K₀ K₁ hK₀ hK₁ f hf x).mono (MeasurableSpace.prod_mono h₀ h₁) le_rfl
  filter_upwards [condExp_second_power μ P h₀ h₁ hi K₀ K₁ hK₀ hK₁ f hf x q hfin,
    ae_lt_top hm₀ hfin'] with a ha hta
  have hJ := PositiveIntegralMoment.probability_jensen P q hq _
    (hAa.comp (measurable_const.prodMk measurable_id : Measurable (fun b : Ω ↦ (a,b))))
  have hM := second_mean_eq μ P h₁ K₀ K₁ hK₀ hK₁ f hf x k hk a
  change (∫⁻ b, A (a,b) ∂P)^q ≤ ∫⁻ b, A (a,b)^q ∂P at hJ
  rw [hM] at hJ
  rw [ha]
  simpa only [← ENNReal.toReal_rpow] using ENNReal.toReal_mono hta.ne hJ

include h₀ h₁ hi hK₀ hK₁ hf in
/-- Pointwise conditional profile smoothing for the actual independent split. -/
theorem conditional_upper_second (H₀ : X → ℝ≥0∞) (hH : Measurable H₀)
    (hH₀ : ∀ z, H₀ z ≠ 0) (hHtop : ∀ z, H₀ z ≠ ⊤) (q : ℝ) (hq : 1 ≤ q)
    (hKq : ∀ z, (∫⁻ b, K₁ ((x,z),b)^q ∂P) ≤ H₀ z ^ q)
    (hfin : (∫⁻ a, A (a,a)^q ∂P) ≠ ⊤) :
    (fun a ↦ ENNReal.ofReal (P[fun a ↦ (A (a,a)).toReal^q | m₀] a)) ≤ᵐ[P]
      (fun a ↦ (H H₀ a)^q) := by
  let : MeasurableSpace Ω := mΩ
  have hK₁a : Measurable K₁ := hK₁.mono (MeasurableSpace.prod_mono le_rfl h₁) le_rfl
  have hV : @Measurable _ _ (mX.prod m₀) _ V :=
    @NonnegativeKernelOperator.measurable_apply X Ω mX m₀ μ _ K₀ hK₀ f hf
  have hm := (measurable_split_average μ K₀ K₁ hK₀ hK₁ f hf x).pow_const q
  have hm₀ := (IndependentSigmaConditional.measurable_rightMean P h₁ _ hm).mono h₀ le_rfl
  have hfin' : (∫⁻ a, ∫⁻ b, A (a,b)^q ∂P ∂P) ≠ ⊤ := by
    rwa [IndependentSigmaConditional.lintegral_rightMean P h₀ h₁ hi _ hm]
  filter_upwards [condExp_second_power μ P h₀ h₁ hi K₀ K₁ hK₀ hK₁ f hf x q hfin,
    ae_lt_top hm₀ hfin'] with a ha hta
  rw [ha, ENNReal.ofReal_toReal hta.ne]
  exact PositiveIntegralMoment.kernel_moment μ P q hq K₁ hK₁a x H₀ (fun z ↦ V (z,a)) hH
    (hV.comp (measurable_id.prodMk measurable_const)) hH₀ hHtop hKq

end BCCK.IndependentKernelConditional
