module

public import PAM.TensorTimeLastSlot
public import PAM.L2FubiniSections
public import PAM.CompletedTensorMap
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Product-time realization with the last time separated

The split retains the `Fin.castSucc` prefix. The value map uses only Hilbert
tensor completion and the actual L² Fubini isometry; no spatial covariance
estimate or stochastic integral enters its construction.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped TensorProduct NNReal ENNReal

noncomputable section

namespace PAM.TensorTimeLastFubini

/-- Separate the final time from the original finite tuple. -/
def split (n : ℕ) : (Fin (n + 1) → ℝ≥0) ≃ᵐ ℝ≥0 × (Fin n → ℝ≥0) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ≥0) (Fin.last n)

/-- The last-coordinate split preserves the original product time measures. -/
theorem measurePreserving_split (n : ℕ) :
    MeasurePreserving (split n) (TensorTimePower.timePi (n + 1))
      (HilbertStepEnergy.timeMeasure.prod (TensorTimePower.timePi n)) :=
  measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ HilbertStepEnergy.timeMeasure) (Fin.last n)

/-- The prefix keeps its increasing original indices. -/
theorem split_apply (n : ℕ) (s : Fin (n + 1) → ℝ≥0) :
    split n s = (s (Fin.last n), fun i ↦ s i.castSucc) := by
  change (s (Fin.last n), fun i ↦ s ((Fin.last n).succAbove i)) = _
  simp

/-- Reassembling the separated time is exactly `Fin.snoc`. -/
theorem split_symm_apply (n : ℕ) (p : ℝ≥0 × (Fin n → ℝ≥0)) :
    (split n).symm p = Fin.snoc p.2 p.1 := by
  apply (split n).injective
  rw [MeasurableEquiv.apply_symm_apply, split_apply]
  simp

universe u v
variable (S : Type u) [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Turn a prefix/spatial tensor into the original final-slot spatial tensor. -/
def append (n : ℕ) :
    Completion (OrderedWienerTensor.HilbertPower S n ⊗[ℝ] S) →ₗᵢ[ℝ]
      OrderedWienerTensor.HilbertPower S (n + 1) :=
  ((OrderedWienerTensor.permute S (finRotate (n + 1))).comp
    (TensorTimePower.collapse S n).toLinearIsometry).comp
      (TensorProduct.commIsometry ℝ
        (OrderedWienerTensor.HilbertPower S n) S).toLinearIsometry.completion

/-- The value map really appends the supplied vector to the completed prefix. -/
theorem append_tmul (n : ℕ) (w : OrderedWienerTensor.HilbertPower S n) (v : S) :
    append S n ((w ⊗ₜ[ℝ] v : _ ⊗[ℝ] _) : Completion (_ ⊗[ℝ] _)) =
      TensorTimeLastSlot.appendLast S n v w := by
  unfold append
  change OrderedWienerTensor.permute S (finRotate (n + 1))
    (TensorTimePower.collapse S n
      ((TensorProduct.commIsometry ℝ _ _).toLinearIsometry.completion _)) = _
  rw [LinearIsometry.completion_apply_coe]
  rfl

variable {A : Type v} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- Realize a spatial vector tensored with an arbitrary realized prefix. -/
def value (n : ℕ)
    (R : A →ₗᵢ[ℝ] Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n)) :
    Completion (S ⊗[ℝ] A) →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S (n + 1)) 2 (TensorTimePower.timePi n) :=
  (TensorCompletion.mapLp (TensorTimePower.timePi n) (append S n)).comp
    ((TensorLp.realize (TensorTimePower.timePi n)).comp
      ((CompletedTensorMap.map R (LinearIsometry.id : S →ₗᵢ[ℝ] S)).comp
        (TensorProduct.commIsometry ℝ S A).toLinearIsometry.completion))

/-- The completed value realization retains its literal final-slot section. -/
theorem value_tmul_ae_eq (n : ℕ)
    (R : A →ₗᵢ[ℝ] Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n))
    (v : S) (h : A) :
    value S n R ((v ⊗ₜ[ℝ] h : S ⊗[ℝ] A) : Completion (S ⊗[ℝ] A))
      =ᵐ[TensorTimePower.timePi n]
        (fun s ↦ TensorTimeLastSlot.appendLast S n v (R h s)) := by
  change TensorCompletion.mapLp _ (append S n)
    (TensorLp.realize _ (CompletedTensorMap.map R LinearIsometry.id
      ((TensorProduct.commIsometry ℝ S A).toLinearIsometry.completion _))) =ᵐ[_] _
  rw [LinearIsometry.completion_apply_coe]
  change TensorCompletion.mapLp _ (append S n)
    (TensorLp.realize _ (CompletedTensorMap.map R LinearIsometry.id
      ((h ⊗ₜ[ℝ] v : A ⊗[ℝ] S) : Completion (A ⊗[ℝ] S)))) =ᵐ[_] _
  rw [CompletedTensorMap.map_tmul]
  simp only [LinearIsometry.id_apply]
  filter_upwards [TensorCompletion.mapLp_ae_eq _ (append S n)
      (TensorLp.realize _ ((R h ⊗ₜ[ℝ] v : _ ⊗[ℝ] _) : Completion (_ ⊗[ℝ] _))),
    TensorLp.realize_tmul_ae_eq (TensorTimePower.timePi n) (R h) v] with s hs ht
  rw [hs, ht, append_tmul]

/-- Uncurry the realized last-time row, then restore its original tuple indices. -/
def product (n : ℕ)
    (R : A →ₗᵢ[ℝ] Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n)) :
    Lp (Completion (S ⊗[ℝ] A)) 2 HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S (n + 1)) 2
        (TensorTimePower.timePi (n + 1)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (split n) (measurePreserving_split n)).comp
    ((L2Fubini.uncurry HilbertStepEnergy.timeMeasure (TensorTimePower.timePi n)).comp
      (TensorCompletion.mapLp HilbertStepEnergy.timeMeasure (value S n R)))

/-- Actual almost-everywhere sections characterize the completed product map. -/
theorem product_eq_of_sections (n : ℕ)
    (R : A →ₗᵢ[ℝ] Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n))
    (h : Lp (Completion (S ⊗[ℝ] A)) 2 HilbertStepEnergy.timeMeasure)
    (f : Lp (OrderedWienerTensor.HilbertPower S (n + 1)) 2
      (TensorTimePower.timePi (n + 1)))
    (hsection : ∀ᵐ r ∂HilbertStepEnergy.timeMeasure,
      value S n R (h r) =ᵐ[TensorTimePower.timePi n] (fun s ↦ f (Fin.snoc s r))) :
    product S n R h = f := by
  let mp := measurePreserving_split n
  let q := Lp.compMeasurePreserving (split n).symm (mp.symm (split n)) f
  have hq := Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving f (mp.symm (split n)))
  have he : L2Fubini.uncurry HilbertStepEnergy.timeMeasure (TensorTimePower.timePi n)
      (TensorCompletion.mapLp HilbertStepEnergy.timeMeasure (value S n R) h) = q := by
    apply L2Fubini.uncurry_eq_of_sections
    filter_upwards [TensorCompletion.mapLp_ae_eq _ (value S n R) h, hsection, hq]
      with r hr hs hq
    rw [hr]
    filter_upwards [hs, hq] with s hs hq
    exact hs.trans (by simpa only [Function.comp_apply, split_symm_apply] using hq.symm)
  change Lp.compMeasurePreserving (split n) mp
    (L2Fubini.uncurry HilbertStepEnergy.timeMeasure (TensorTimePower.timePi n)
      (TensorCompletion.mapLp HilbertStepEnergy.timeMeasure (value S n R) h)) = f
  rw [he]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving q mp,
    mp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (mp.symm (split n)))] with s hs ht
  exact hs.trans (by simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using ht)

/-- Absolute L² series and actual sections may be exchanged with the last-time
Fubini map. Only the series index, not any ambient spatial domain, is countable. -/
theorem product_tsum_eq_of_sections {ι : Type*} [Countable ι] (n : ℕ)
    (R : A →ₗᵢ[ℝ] Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n))
    (h : ι → Lp (Completion (S ⊗[ℝ] A)) 2 HilbertStepEnergy.timeMeasure)
    (hn : Summable (fun i ↦ ‖h i‖))
    (w : ι → ℝ≥0 → (Fin n → ℝ≥0) → OrderedWienerTensor.HilbertPower S (n + 1))
    (f : Lp (OrderedWienerTensor.HilbertPower S (n + 1)) 2
      (TensorTimePower.timePi (n + 1)))
    (hrep : ∀ i, ∀ᵐ r ∂HilbertStepEnergy.timeMeasure,
      value S n R (h i r) =ᵐ[TensorTimePower.timePi n] w i r)
    (hsum : ∀ᵐ r ∂HilbertStepEnergy.timeMeasure, ∀ᵐ s ∂TensorTimePower.timePi n,
      HasSum (fun i ↦ w i r s) (f (Fin.snoc s r))) :
    product S n R (∑' i, h i) = f := by
  have hfinite : (∑' i, ‖h i‖ₑ) ≠ ∞ := by
    simpa only [ofReal_norm] using hn.tsum_ofReal_ne_top
  have ha : ∀ᵐ r ∂HilbertStepEnergy.timeMeasure, Summable (fun i ↦ ‖h i r‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    simpa only [← Lp.enorm_def] using hfinite
  apply product_eq_of_sections
  filter_upwards [Lp.hasSum_coeFn_tsum hfinite, ha, ae_all_iff.mpr hrep, hsum]
    with r hr ha hrep hsum
  have hs := (value S n R).toContinuousLinearMap.hasSum hr
  change HasSum (fun i ↦ value S n R (h i r))
    (value S n R ((∑' i, h i) r)) at hs
  have hn' : Summable (fun i ↦ ‖value S n R (h i r)‖) := by
    simpa only [(value S n R).norm_map] using ha
  have hfinite' : (∑' i, ‖value S n R (h i r)‖ₑ) ≠ ∞ := by
    simpa only [ofReal_norm] using hn'.tsum_ofReal_ne_top
  have he := Lp.hasSum_coeFn_tsum hfinite'
  rw [hs.tsum_eq] at he
  filter_upwards [he, ae_all_iff.mpr hrep, hsum] with s hs hr hw
  exact (hs.congr_fun (fun i ↦ (hr i).symm)).unique hw

end PAM.TensorTimeLastFubini
