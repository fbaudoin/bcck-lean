module

public import PAM.L2FubiniTime

/-!
# Onto product L² Fubini for sigma-finite sample measures

Extension by zero transports the proved finite-measure realization into the
original sample measure. Finite spanning sets and actual L² indicator limits
then prove surjectivity, without a global separability assumption.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct NNReal ENNReal Topology symmDiff

noncomputable section

namespace PAM.L2ExtendByZero

variable {X E : Type*} [MeasurableSpace X]
variable (μ μ' : Measure X) (A : Set X) (hA : MeasurableSet A) (hμ : μ' = μ.restrict A)
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal extension by zero from a restricted measure to its original measure. -/
def value (f : Lp E 2 μ') : Lp E 2 μ :=
  ((memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr
    (hμ ▸ Lp.memLp f)).toLp (A.indicator f)

omit [NormedSpace ℝ E] in
/-- Extension retains the actual zero-outside representative. -/
theorem value_ae_eq (f : Lp E 2 μ') : value μ μ' A hA hμ f =ᵐ[μ] A.indicator f :=
  ((memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr (hμ ▸ Lp.memLp f)).coeFn_toLp

omit [NormedSpace ℝ E] in
/-- The original restricted L² norm is preserved exactly. -/
theorem norm_value (f : Lp E 2 μ') : ‖value μ μ' A hA hμ f‖ = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (value_ae_eq μ μ' A hA hμ f),
    eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet, ← hμ, ← Lp.norm_def]

/-- Zero extension is an actual linear isometry on the given L² classes. -/
def extend : Lp E 2 μ' →ₗᵢ[ℝ] Lp E 2 μ where
  toFun := value μ μ' A hA hμ
  map_add' f g := by
    apply Lp.ext
    have ha : ∀ᵐ x ∂μ.restrict A, (f + g) x = f x + g x := by
      rw [← hμ]
      exact Lp.coeFn_add f g
    rw [ae_restrict_iff' hA] at ha
    filter_upwards [value_ae_eq μ μ' A hA hμ (f + g),
      value_ae_eq μ μ' A hA hμ f, value_ae_eq μ μ' A hA hμ g,
      Lp.coeFn_add (value μ μ' A hA hμ f) (value μ μ' A hA hμ g), ha] with x hs hf hg ha hr
    rw [hs, ha]
    simp only [Pi.add_apply]
    rw [hf, hg]
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, hr hx]
    · simp only [Set.indicator_of_notMem hx, zero_add]
  map_smul' c f := by
    apply Lp.ext
    have ha : ∀ᵐ x ∂μ.restrict A, (c • f) x = c • f x := by
      rw [← hμ]
      exact Lp.coeFn_smul c f
    rw [ae_restrict_iff' hA] at ha
    filter_upwards [value_ae_eq μ μ' A hA hμ (c • f), value_ae_eq μ μ' A hA hμ f,
      Lp.coeFn_smul c (value μ μ' A hA hμ f), ha] with x hs hf ha hr
    simp only [RingHom.id_apply]
    rw [hs, ha]
    simp only [Pi.smul_apply]
    rw [hf]
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, hr hx]
    · simp only [Set.indicator_of_notMem hx, smul_zero]
  norm_map' := norm_value μ μ' A hA hμ

/-- The bundled zero extension has the original literal representative. -/
theorem extend_ae_eq (f : Lp E 2 μ') : extend μ μ' A hA hμ f =ᵐ[μ] A.indicator f :=
  value_ae_eq μ μ' A hA hμ f

end PAM.L2ExtendByZero

namespace PAM.L2Fubini

variable {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Restricting the sample measure is exactly restricting the product to the
original full-time/sample-set rectangle. -/
theorem product_restrict_sample (A : Set Ω) :
    HilbertStepEnergy.timeMeasure.prod (μ.restrict A) =
      (HilbertStepEnergy.timeMeasure.prod μ).restrict (univ ×ˢ A) := by
  simpa only [Measure.restrict_univ] using
    Measure.prod_restrict (μ := HilbertStepEnergy.timeMeasure) (ν := μ) univ A

/-- Zero extension of a sample L² class retains the full original measure. -/
def extendSample (A : Set Ω) (hA : MeasurableSet A) :
    Lp E 2 (μ.restrict A) →ₗᵢ[ℝ] Lp E 2 μ :=
  L2ExtendByZero.extend μ (μ.restrict A) A hA rfl

/-- Product zero extension, with its measure identity proved explicitly. -/
def extendProduct (A : Set Ω) (hA : MeasurableSet A) :
    Lp E 2 (HilbertStepEnergy.timeMeasure.prod (μ.restrict A)) →ₗᵢ[ℝ]
      Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ) :=
  L2ExtendByZero.extend _ _ (univ ×ˢ A) (MeasurableSet.univ.prod hA)
    (product_restrict_sample μ A)

/-- Extending the sample tensor factor and completing preserves its original norm. -/
def extendTensor (A : Set Ω) (hA : MeasurableSet A) :
    Completion (Lp E 2 (μ.restrict A) ⊗[ℝ] Lp ℝ 2 HilbertStepEnergy.timeMeasure) →ₗᵢ[ℝ]
      Completion (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 HilbertStepEnergy.timeMeasure) :=
  ((Completion.toComplₗᵢ : (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 HilbertStepEnergy.timeMeasure) →ₗᵢ[ℝ] _).comp
    (TensorProduct.mapIsometry (extendSample (E := E) μ A hA) LinearIsometry.id)).fromCompletion

omit [SigmaFinite μ] [CompleteSpace E] in
/-- Sample zero extension has its original literal support. -/
theorem extendSample_ae_eq (A : Set Ω) (hA : MeasurableSet A) (r : Lp E 2 (μ.restrict A)) :
    extendSample μ A hA r =ᵐ[μ] A.indicator r :=
  L2ExtendByZero.extend_ae_eq _ _ _ _ _ _

omit [CompleteSpace E] in
/-- Product zero extension has its original literal support. -/
theorem extendProduct_ae_eq (A : Set Ω) (hA : MeasurableSet A)
    (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod (μ.restrict A))) :
    extendProduct μ A hA f =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] (univ ×ˢ A).indicator f :=
  L2ExtendByZero.extend_ae_eq _ _ _ _ _ _

omit [CompleteSpace E] in
/-- Zero extension commutes with the actual scalar-time/sample-vector rows. -/
theorem extendProduct_row (A : Set Ω) (hA : MeasurableSet A)
    (r : Lp E 2 (μ.restrict A)) (h : Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
    extendProduct μ A hA (row HilbertStepEnergy.timeMeasure (μ.restrict A) r h) =
      row HilbertStepEnergy.timeMeasure μ (extendSample μ A hA r) h := by
  apply Lp.ext
  have hrow : ∀ᵐ p : ℝ≥0 × Ω ∂(HilbertStepEnergy.timeMeasure.prod μ).restrict (univ ×ˢ A),
      row HilbertStepEnergy.timeMeasure (μ.restrict A) r h p = h p.1 • r p.2 := by
    rw [← product_restrict_sample μ A]
    exact row_ae_eq _ _ r h
  rw [ae_restrict_iff' (MeasurableSet.univ.prod hA)] at hrow
  filter_upwards [extendProduct_ae_eq μ A hA (row _ _ r h), hrow,
    row_ae_eq HilbertStepEnergy.timeMeasure μ (extendSample μ A hA r) h,
    (Measure.quasiMeasurePreserving_snd (μ := HilbertStepEnergy.timeMeasure) (ν := μ)).ae_eq_comp
      (extendSample_ae_eq μ A hA r)] with p hp hr hrow he
  simp only [Function.comp_apply] at he
  rw [hp, hrow, he]
  by_cases hpa : p.2 ∈ A
  · have hx : p ∈ univ ×ˢ A := ⟨mem_univ _, hpa⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hpa, hr hx]
  · have hx : p ∉ univ ×ˢ A := fun h ↦ hpa h.2
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hpa, smul_zero]

omit [SigmaFinite μ] [CompleteSpace E] in
/-- Tensor extension acts literally on every finite pure row. -/
theorem extendTensor_tmul (A : Set Ω) (hA : MeasurableSet A)
    (r : Lp E 2 (μ.restrict A)) (h : Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
    extendTensor μ A hA ((r ⊗ₜ[ℝ] h : Lp E 2 (μ.restrict A) ⊗[ℝ]
      Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
        Completion (Lp E 2 (μ.restrict A) ⊗[ℝ] Lp ℝ 2 HilbertStepEnergy.timeMeasure)) =
      ((extendSample μ A hA r ⊗ₜ[ℝ] h : Lp E 2 μ ⊗[ℝ]
        Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
          Completion (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 HilbertStepEnergy.timeMeasure)) := by
  rw [extendTensor, LinearIsometry.fromCompletion_apply_coe]
  rfl

/-- Product realization commutes with extension from every measurable sample set. -/
theorem realize_extendTensor (A : Set Ω) (hA : MeasurableSet A)
    (z : Completion (Lp E 2 (μ.restrict A) ⊗[ℝ] Lp ℝ 2 HilbertStepEnergy.timeMeasure)) :
    realize HilbertStepEnergy.timeMeasure μ (extendTensor μ A hA z) =
      extendProduct μ A hA (realize HilbertStepEnergy.timeMeasure (μ.restrict A) z) := by
  refine Completion.induction_on z
    (isClosed_eq ((realize HilbertStepEnergy.timeMeasure μ).continuous.comp
      (extendTensor μ A hA).continuous) ((extendProduct μ A hA).continuous.comp
        (realize HilbertStepEnergy.timeMeasure (μ.restrict A)).continuous)) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r h =>
    rw [extendTensor_tmul, realize_tmul, realize_tmul, extendProduct_row]
  | add z w hz hw =>
    simp only [Completion.coe_add, map_add, hz, hw]

/-- Every zero-extended finite-sample product L² class is in the original
full-sample realization image. -/
theorem extendProduct_mem_range (A : Set Ω) (hA : MeasurableSet A) (hfin : μ A < ∞)
    (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod (μ.restrict A))) :
    extendProduct μ A hA f ∈ LinearMap.range (realize (E := E) HilbertStepEnergy.timeMeasure μ).toLinearMap := by
  have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  obtain ⟨z, hz⟩ := surjective_realize_time (μ.restrict A) f
  refine ⟨extendTensor μ A hA z, ?_⟩
  rw [LinearIsometry.coe_toLinearMap, realize_extendTensor, hz]

/-- A finite-measure product indicator localized to a finite sample set
belongs to the original realization image. -/
theorem localized_indicator_mem_range (A : Set Ω) (hA : MeasurableSet A) (hAfin : μ A < ∞)
    (C : Set (ℝ≥0 × Ω)) (hC : MeasurableSet C)
    (hCfin : (HilbertStepEnergy.timeMeasure.prod μ) C ≠ ∞) (v : E) :
    indicatorConstLp 2 (hC.inter (MeasurableSet.univ.prod hA))
      (ne_top_of_le_ne_top hCfin (measure_mono inter_subset_left)) v ∈
      LinearMap.range (realize (E := E) HilbertStepEnergy.timeMeasure μ).toLinearMap := by
  have hfin : (HilbertStepEnergy.timeMeasure.prod (μ.restrict A)) C ≠ ∞ := by
    rw [product_restrict_sample, Measure.restrict_apply hC]
    exact ne_top_of_le_ne_top hCfin (measure_mono inter_subset_left)
  let f := indicatorConstLp 2 hC hfin v
  have hm := extendProduct_mem_range μ A hA hAfin f
  have he : extendProduct μ A hA f =
      indicatorConstLp 2 (hC.inter (MeasurableSet.univ.prod hA))
        (ne_top_of_le_ne_top hCfin (measure_mono inter_subset_left)) v := by
    apply Lp.ext
    have hf : ∀ᵐ p : ℝ≥0 × Ω ∂(HilbertStepEnergy.timeMeasure.prod μ).restrict (univ ×ˢ A),
        f p = C.indicator (fun _ ↦ v) p := by
      rw [← product_restrict_sample μ A]
      exact indicatorConstLp_coeFn
    rw [ae_restrict_iff' (MeasurableSet.univ.prod hA)] at hf
    filter_upwards [extendProduct_ae_eq μ A hA f, hf,
      indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
        (hs := hC.inter (MeasurableSet.univ.prod hA))
        (hμs := ne_top_of_le_ne_top hCfin (measure_mono inter_subset_left)) (c := v)]
      with p hp hf hi
    rw [hp, hi]
    by_cases hpa : p ∈ univ ×ˢ A
    · rw [Set.indicator_of_mem hpa, hf hpa]
      by_cases hpc : p ∈ C <;> simp [hpc, hpa]
    · simp [hpa]
  exact he ▸ hm

/-- Finite-measure product sets have vanishing tails outside the actual
sigma-finite sample spanning sets. -/
theorem tendsto_sample_tail {C : Set (ℝ≥0 × Ω)} (hC : MeasurableSet C)
    (hCfin : (HilbertStepEnergy.timeMeasure.prod μ) C < ∞) :
    Filter.Tendsto (fun n : ℕ ↦ (HilbertStepEnergy.timeMeasure.prod μ)
      (C \ (univ ×ˢ spanningSets μ n))) Filter.atTop (𝓝 0) := by
  let ν := HilbertStepEnergy.timeMeasure.prod μ
  let R (n : ℕ) := C \ (univ ×ˢ spanningSets μ n)
  have hm : ∀ n, NullMeasurableSet (R n) ν := fun n ↦
    (hC.diff (MeasurableSet.univ.prod (measurableSet_spanningSets μ n))).nullMeasurableSet
  have hanti : Antitone R := fun i j hij ↦
    sdiff_subset_sdiff_right (prod_mono Subset.rfl (monotone_spanningSets μ hij))
  have hfinite : ∃ n, ν (R n) ≠ ∞ :=
    ⟨0, ne_top_of_lt ((measure_mono sdiff_subset).trans_lt hCfin)⟩
  have hz : ν (⋂ n, R n) = 0 := by
    have he : (⋂ n, R n) = ∅ := by
      ext p
      simp only [mem_iInter, mem_empty_iff_false, iff_false]
      intro hp
      exact (hp (spanningSetsIndex μ p.2)).2 ⟨mem_univ _, mem_spanningSetsIndex μ p.2⟩
    rw [he, measure_empty]
  simpa only [hz, Function.comp_def, R, ν] using tendsto_measure_iInter_atTop hm hanti hfinite

/-- Product L² realization is onto for the full original sigma-finite sample
measure, by finite localization and actual indicator L² convergence. -/
theorem surjective_realize_time_sigmaFinite :
    Function.Surjective (realize (E := E) HilbertStepEnergy.timeMeasure μ) := by
  let R := LinearMap.range (realize (E := E) HilbertStepEnergy.timeMeasure μ).toLinearMap
  have hR : IsClosed (R : Set (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))) :=
    isClosed_range_realize _ μ
  intro f
  change f ∈ R
  refine Lp.induction (by norm_num) (fun g ↦ g ∈ R) ?_
    (fun _ _ _ _ _ hf hg ↦ R.add_mem hf hg) hR f
  intro v C hC hCfin
  let Cn (n : ℕ) := C ∩ (univ ×ˢ spanningSets μ n)
  have hnm (n : ℕ) : MeasurableSet (Cn n) :=
    hC.inter (MeasurableSet.univ.prod (measurableSet_spanningSets μ n))
  have hnf (n : ℕ) : (HilbertStepEnergy.timeMeasure.prod μ) (Cn n) ≠ ∞ :=
    ne_top_of_le_ne_top hCfin.ne (measure_mono inter_subset_left)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (HilbertStepEnergy.timeMeasure.prod μ)
      (Cn n ∆ C)) Filter.atTop (𝓝 0) := by
    convert tendsto_sample_tail μ hC hCfin using 1
    funext n
    congr 1
    ext p
    simp only [Cn, mem_symmDiff, mem_inter_iff, mem_sdiff]
    tauto
  have hi := tendsto_indicatorConstLp_set (p := (2 : ℝ≥0∞)) (c := v)
    (hs := hC) (hμs := hCfin.ne) (ht := hnm) (hμt := hnf) ENNReal.ofNat_ne_top hlim
  apply hR.mem_of_tendsto hi
  exact Filter.Eventually.of_forall (fun n ↦ localized_indicator_mem_range μ
    (spanningSets μ n) (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n)
    C hC hCfin.ne v)

/-- The actual uncurry map is onto without a finite-total-measure assumption. -/
theorem surjective_uncurry_time_sigmaFinite :
    Function.Surjective (uncurry (E := E) HilbertStepEnergy.timeMeasure μ) := by
  intro f
  obtain ⟨h, hh⟩ := surjective_realize_time_sigmaFinite (E := E) μ f
  refine ⟨ScalarTensorLp.equivalence (S := Lp E 2 μ) HilbertStepEnergy.timeMeasure h, ?_⟩
  change realize HilbertStepEnergy.timeMeasure μ
    ((ScalarTensorLp.equivalence (S := Lp E 2 μ) HilbertStepEnergy.timeMeasure).symm
      (ScalarTensorLp.equivalence (S := Lp E 2 μ) HilbertStepEnergy.timeMeasure h)) = f
  rw [LinearIsometryEquiv.symm_apply_apply, hh]

/-- The genuine sigma-finite time/product L² Fubini equivalence. -/
def equivalenceSigmaFinite : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ) ≃ₗᵢ[ℝ]
    Lp (Lp E 2 μ) 2 HilbertStepEnergy.timeMeasure :=
  (LinearIsometryEquiv.ofSurjective (uncurry HilbertStepEnergy.timeMeasure μ)
    (surjective_uncurry_time_sigmaFinite μ)).symm

end PAM.L2Fubini
