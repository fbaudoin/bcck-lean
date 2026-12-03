module
public import BCCK.GaussianProductMix
public import BCCK.GaussianSequenceSplit
public import BCCK.GaussianFiniteCoordinates
public import Mathlib.Probability.Independence.ZeroOne

/-! # Positivity improvement of actual countable-product Gaussian averaging

A literal nonnegative copied integral has a zero event depending only on the
retained tail after every finite prefix. Exact tail measurability discharges
Kolmogorov's zero-one premise; the genuine preserved extended integral rules
out probability one. The actual copied-product L² operator is therefore
positivity improving, with all section integrability derived.

This is a theorem on the genuine countable standard Gaussian product law.
Identification with spectral damping of an arbitrary original given noise
remains a separate proof; no probability-space isomorphism is assumed here.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianSequencePositivity
local notation "Γ" => GaussianProductMix.law ℕ
local notation "Γf" => (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))
local notation "mix" => GaussianProductMix.mix
local notation "join" => GaussianSequenceSplit.join
local notation "tail" => GaussianSequenceSplit.tail
local notation "head" => GaussianSequenceSplit.head

/-- The actual nonnegative extended integral over the original independent copy. -/
def kernel (a : ℝ) (f : (ℕ → ℝ) → ℝ≥0∞) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, f (mix a (x,z)) ∂Γ

/-- The literal sequence mixture is measurable for every real correlation parameter. -/
theorem measurable_mix (a : ℝ) : Measurable (GaussianProductMix.mix (ι := ℕ) a) := by
  unfold GaussianProductMix.mix
  fun_prop

/-- Genuine measurable section integration makes the copied kernel measurable. -/
theorem measurable_kernel (a : ℝ) (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (kernel a f) :=
  (hf.comp (measurable_mix a)).lintegral_prod_right'

/-- The finite initial coordinates have been integrated against their original law. -/
def reduced (n : ℕ) (a : ℝ) (f : (ℕ → ℝ) → ℝ≥0∞) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ h, f (join n (h,mix a (x,z))) ∂Γf n ∂Γ

/-- This remaining-tail expression is measurable, with no integrability premise. -/
theorem measurable_reduced (n : ℕ) (a : ℝ) (f : (ℕ → ℝ) → ℝ≥0∞)
    (hf : Measurable f) : Measurable (reduced n a f) := by
  have hm : Measurable (fun q : ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin n → ℝ) ↦
      f (join n (q.2,mix a q.1))) :=
    hf.comp ((GaussianSequenceSplit.measurable_join n).comp
      (measurable_snd.prodMk ((measurable_mix a).comp measurable_fst)))
  exact hm.lintegral_prod_right'.lintegral_prod_right'

/-- The literal zero event no longer depends on the retained finite initial block. -/
theorem kernel_zero_iff_reduced (a : ℝ) (ha : |a| < 1) (f : (ℕ → ℝ) → ℝ≥0∞)
    (hf : Measurable f) (n : ℕ) (x : ℕ → ℝ) :
    kernel a f x = 0 ↔ reduced n a f (tail n x) = 0 := by
  have hF : Measurable (fun q : (Fin n → ℝ) × (ℕ → ℝ) ↦
      f (mix a (x,join n q))) :=
    hf.comp ((measurable_mix a).comp
      (measurable_const.prodMk (GaussianSequenceSplit.measurable_join n)))
  have hsplit : kernel a f x =
      ∫⁻ z, ∫⁻ h, f (join n
        (PAM.GaussianMehler.mixPi a (head n x,h),mix a (tail n x,z))) ∂Γf n ∂Γ := by
    have hFx : Measurable (fun z : ℕ → ℝ ↦ f (mix a (x,z))) :=
      hf.comp ((measurable_mix a).comp (measurable_const.prodMk measurable_id))
    have hm := lintegral_map (μ := (Γf n).prod Γ) hFx
      (GaussianSequenceSplit.measurePreserving_join n).measurable
    rw [(GaussianSequenceSplit.measurePreserving_join n).map_eq] at hm
    change kernel a f x = ∫⁻ q, f (mix a (x,join n q)) ∂(Γf n).prod Γ at hm
    rw [lintegral_prod_symm _ hF.aemeasurable] at hm
    exact hm.trans (lintegral_congr_ae (Eventually.of_forall (fun z ↦
      lintegral_congr_ae (Eventually.of_forall (fun h ↦
        congrArg f (GaussianSequenceSplit.mix_join a n x (h,z)))))))
  have hl : Measurable (fun z : ℕ → ℝ ↦ ∫⁻ h, f (join n
      (PAM.GaussianMehler.mixPi a (head n x,h),mix a (tail n x,z))) ∂Γf n) := by
    have he := hF.comp measurable_swap
    have he' : Measurable (fun q : (ℕ → ℝ) × (Fin n → ℝ) ↦ f (join n
        (PAM.GaussianMehler.mixPi a (head n x,q.2),mix a (tail n x,q.1)))) := by
      simpa only [Function.comp_def, GaussianSequenceSplit.mix_join, Prod.swap] using he
    exact he'.lintegral_prod_right'
  have hr : Measurable (fun z : ℕ → ℝ ↦
      ∫⁻ h, f (join n (h,mix a (tail n x,z))) ∂Γf n) :=
    (hf.comp ((GaussianSequenceSplit.measurable_join n).comp
      (measurable_snd.prodMk ((measurable_mix a).comp
        (measurable_const.prodMk measurable_fst))))).lintegral_prod_right'
  rw [hsplit, reduced, lintegral_eq_zero_iff hl, lintegral_eq_zero_iff hr]
  apply Filter.eventually_congr
  apply Eventually.of_forall
  intro z
  exact GaussianFiniteCoordinates.lintegral_mix_eq_zero_iff a ha n (head n x)
    (fun h ↦ f (join n (h,mix a (tail n x,z))))
    (hf.comp ((GaussianSequenceSplit.measurable_join n).comp
      (measurable_id.prodMk measurable_const)))

end BCCK.GaussianSequencePositivity

namespace BCCK.GaussianSequencePositivity
local notation "Γ" => GaussianProductMix.law ℕ
local notation "tail" => GaussianSequenceSplit.tail

/-- The sigma algebra generated by one original coordinate. -/
@[instance_reducible]
def coordinateSigma (i : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun x : ℕ → ℝ ↦ x i) (inferInstance : MeasurableSpace ℝ)

/-- The literal nonnegative zero event is measurable for the genuine coordinate tail sigma field. -/
theorem measurableSet_kernel_zero_tail (a : ℝ) (ha : |a| < 1)
    (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    MeasurableSet[limsup coordinateSigma atTop] {x | kernel a f x = 0} := by
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  have hm : MeasurableSpace.comap (tail n) (inferInstance : MeasurableSpace (ℕ → ℝ)) ≤
      ⨆ i ≥ n, coordinateSigma i := by
    rw [show tail n = (fun x i ↦ x (n+i)) from rfl, MeasurableSpace.comap_process_pi]
    exact iSup_le (fun i : ℕ ↦ le_iSup_of_le (n+i)
      (le_iSup_of_le (Nat.le_add_right n i) le_rfl))
  have he : {x | kernel a f x = 0} =
      (tail n) ⁻¹' {x | reduced n a f x = 0} := by
    ext x
    exact kernel_zero_iff_reduced a ha f hf n x
  rw [he]
  exact hm _ ((measurableSet_eq_fun (measurable_reduced n a f hf) measurable_const).preimage
    (comap_measurable (tail n)))

/-- Kolmogorov's actual zero-one law applies after the literal tail measurability proof. -/
theorem measure_kernel_zero_eq_zero_or_one (a : ℝ) (ha : |a| < 1)
    (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    Γ {x | kernel a f x = 0} = 0 ∨ Γ {x | kernel a f x = 0} = 1 := by
  have hle : ∀ i, coordinateSigma i ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    fun i ↦ (measurable_pi_apply i).comap_le
  have hi : iIndep coordinateSigma Γ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
  exact measure_zero_or_one_of_measurableSet_limsup_atTop hle hi
    (measurableSet_kernel_zero_tail a ha f hf)

/-- The genuine product mixture conserves its nonnegative extended integral. -/
theorem lintegral_kernel (a : ℝ) (ha : |a| ≤ 1)
    (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, kernel a f x ∂Γ) = ∫⁻ x, f x ∂Γ := by
  have hm := lintegral_map (μ := (Γ).prod Γ) hf
    (GaussianProductMix.measurePreserving_mix ℕ a ha).measurable
  rw [(GaussianProductMix.measurePreserving_mix ℕ a ha).map_eq] at hm
  change (∫⁻ x, ∫⁻ z, f (GaussianProductMix.mix a (x,z)) ∂Γ ∂Γ) = _
  have hc : AEMeasurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦
      f (GaussianProductMix.mix a q)) ((Γ).prod Γ) :=
    (hf.comp (measurable_mix a)).aemeasurable
  exact (lintegral_prod _ hc).symm.trans hm.symm

/-- Every nonzero nonnegative measurable input has a strictly positive copied-product
average almost everywhere, without a finite-integrability or tail-classifier premise. -/
theorem kernel_pos_ae (a : ℝ) (ha : |a| < 1)
    (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) (hz : ¬ f =ᵐ[Γ] 0) :
    ∀ᵐ x ∂Γ, 0 < kernel a f x := by
  have hA : MeasurableSet {x | kernel a f x = 0} :=
    measurableSet_eq_fun (measurable_kernel a f hf) measurable_const
  have hne : Γ {x | kernel a f x = 0} ≠ 1 := by
    intro he
    have hh : kernel a f =ᵐ[Γ] 0 := (mem_ae_iff_prob_eq_one hA).mpr he
    have hzero : (∫⁻ x, f x ∂Γ) = 0 := by
      rw [← lintegral_kernel a ha.le f hf, lintegral_congr_ae hh]
      simp only [Pi.zero_apply, lintegral_zero]
    exact hz ((lintegral_eq_zero_iff hf).mp hzero)
  have hzero := (measure_kernel_zero_eq_zero_or_one a ha f hf).resolve_right hne
  have hh : ∀ᵐ x ∂Γ, kernel a f x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hzero
  filter_upwards [hh] with x hx
  exact pos_iff_ne_zero.mpr hx
end BCCK.GaussianSequencePositivity

namespace BCCK.GaussianSequencePositivity
local notation "Γ" => GaussianProductMix.law ℕ

/-- The actual countable-product copied L² operator is positivity improving.
All section integrability and literal tail measurability have been proved. -/
theorem operator_pos (a : ℝ) (ha : |a| < 1) (F : Lp ℝ 2 Γ)
    (hn : 0 ≤ᵐ[Γ] F) (hz : F ≠ 0) :
    ∀ᵐ x ∂Γ, 0 < GaussianProductMix.operator ℕ a ha.le F x := by
  let f : (ℕ → ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (F z)
  have hf : Measurable f := (Lp.stronglyMeasurable F).measurable.ennreal_ofReal
  have hf0 : ¬ f =ᵐ[Γ] 0 := by
    intro he
    have hF0 : (F : (ℕ → ℝ) → ℝ) =ᵐ[Γ] 0 := by
      filter_upwards [hn, he] with x hx he
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp he) hx
    exact hz (Lp.ext (hF0.trans (Filter.EventuallyEq.symm (Lp.coeFn_zero ℝ 2 Γ))))
  have hp := kernel_pos_ae a ha f hf hf0
  have hnprod : ∀ᵐ q ∂(Γ).prod Γ, 0 ≤ F (GaussianProductMix.mix a q) :=
    (GaussianProductMix.measurePreserving_mix ℕ a ha.le).quasiMeasurePreserving.ae hn
  filter_upwards [hp, GaussianProductMix.operator_ae_eq ℕ a ha.le F,
    GaussianProductMix.integrable_sections ℕ a ha.le F, Measure.ae_ae_of_ae_prod hnprod]
      with x hp he hi hn
  rw [he]
  apply ENNReal.ofReal_pos.mp
  have hi' : ENNReal.ofReal (∫ z, F (GaussianProductMix.mix a (x,z)) ∂Γ) = kernel a f x :=
    ofReal_integral_eq_lintegral_ofReal hi hn
  rw [hi']
  exact hp

end BCCK.GaussianSequencePositivity
