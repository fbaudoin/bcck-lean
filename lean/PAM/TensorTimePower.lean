module

public import PAM.TensorLpProduct
public import PAM.OrderedWienerPure
public import PAM.HilbertStepLp
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Literal time/spatial realization of all deterministic Hilbert tensor powers

The full deterministic time/spatial Hilbert power is mapped isometrically into
spatial-tensor-valued L² on the actual finite product of time measures. The
construction is recursive on genuine Hilbert tensor completions; its pure
tensors retain their literal finite-tuple representatives. No stochastic or
simplex-density premise occurs.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped TensorProduct NNReal ENNReal

noncomputable section

namespace PAM.TensorTimePower

/-- The original nonnegative Lebesgue time measure on a finite tuple. -/
def timePi (n : ℕ) : Measure (Fin n → ℝ≥0) :=
  Measure.pi (fun _ ↦ HilbertStepEnergy.timeMeasure)

instance timePi_sigmaFinite (n : ℕ) : SigmaFinite (timePi n) := by
  unfold timePi
  infer_instance

instance timePi_zero_probability : IsProbabilityMeasure (timePi 0) where
  measure_univ := by simp [timePi]

universe u

variable (S : Type u) [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The actual one-time deterministic Hilbert space, before taking powers. -/
abbrev TimeSpace := Lp S 2 HilbertStepEnergy.timeMeasure

/-- Scalar order zero is realized on its actual zero-fold product probability measure. -/
def zero : OrderedWienerTensor.HilbertPower (TimeSpace S) 0 →ₗᵢ[ℝ]
    Lp (OrderedWienerTensor.HilbertPower S 0) 2 (timePi 0) where
  toLinearMap := Lp.constₗ 2 (timePi 0) ℝ
  norm_map' x := by
    change ‖Lp.const 2 (timePi 0) (x : OrderedWienerTensor.HilbertPower S 0)‖ =
      ‖(x : OrderedWienerTensor.HilbertPower S 0)‖
    rw [Lp.norm_const' (p := (2 : ℝ≥0∞)) (μ := timePi 0)
      (c := (x : OrderedWienerTensor.HilbertPower S 0)) (by norm_num) (by norm_num)]
    simp

/-- Split a finite time tuple into its first coordinate and remaining coordinates. -/
def split (n : ℕ) : (Fin (n + 1) → ℝ≥0) ≃ᵐ ℝ≥0 × (Fin n → ℝ≥0) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ≥0) 0

/-- Splitting uses exactly the original finite product time measure. -/
theorem measurePreserving_split (n : ℕ) :
    MeasurePreserving (split n) (timePi (n + 1))
      (HilbertStepEnergy.timeMeasure.prod (timePi n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ HilbertStepEnergy.timeMeasure) 0

/-- A finite time-space tensor placed in its actual recursive Hilbert completion. -/
def headTensor (n : ℕ) (h : TimeSpace S)
    (u : OrderedWienerTensor.Power (TimeSpace S) n) :
    OrderedWienerTensor.HilbertPower (TimeSpace S) (n + 1) :=
  ((h ⊗ₜ[ℝ] u : TimeSpace S ⊗[ℝ] OrderedWienerTensor.Power (TimeSpace S) n) :
    Completion (TimeSpace S ⊗[ℝ] OrderedWienerTensor.Power (TimeSpace S) n))

/-- Collapse the completion of the spatial tail factor to the original
recursive spatial Hilbert power. -/
def collapse (n : ℕ) :
    Completion (S ⊗[ℝ] OrderedWienerTensor.HilbertPower S n) ≃ₗᵢ[ℝ]
      OrderedWienerTensor.HilbertPower S (n + 1) :=
  (TensorCompletion.right (E := S) (F := OrderedWienerTensor.Power S n)).symm

/-- One recursive step of the original tensor-time realization. -/
def step (n : ℕ)
    (R : OrderedWienerTensor.HilbertPower (TimeSpace S) n →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S n) 2 (timePi n)) :
    OrderedWienerTensor.HilbertPower (TimeSpace S) (n + 1) →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S (n + 1)) 2 (timePi (n + 1)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (split n) (measurePreserving_split n)).comp
      ((TensorCompletion.mapLp (HilbertStepEnergy.timeMeasure.prod (timePi n))
        (collapse S n).toLinearIsometry).comp
        ((TensorLpProduct.realize HilbertStepEnergy.timeMeasure (timePi n)).comp
          (TensorProduct.mapIsometry (LinearIsometry.id : TimeSpace S →ₗᵢ[ℝ] TimeSpace S)
            (R.comp (Completion.toComplₗᵢ : OrderedWienerTensor.Power (TimeSpace S) n →ₗᵢ[ℝ]
              OrderedWienerTensor.HilbertPower (TimeSpace S) n))).completion))

/-- A spatial head vector is prepended to a completed spatial tail tensor,
with the original recursively defined Hilbert tensor norm. -/
def prepend (n : ℕ) (v : S) (w : OrderedWienerTensor.HilbertPower S n) :
    OrderedWienerTensor.HilbertPower S (n + 1) :=
  collapse S n
    (((v ⊗ₜ[ℝ] w : S ⊗[ℝ] OrderedWienerTensor.HilbertPower S n)) :
      Completion (S ⊗[ℝ] OrderedWienerTensor.HilbertPower S n))

/-- Prepending a vector preserves the literal completed pure tensor. -/
theorem prepend_pure {n : ℕ} (v : S) (w : Fin n → S) :
    prepend S n v (OrderedWienerTensor.pureHilbert S w) =
      OrderedWienerTensor.pureHilbert S (Fin.cons v w) := by
  exact TensorCompletion.right_symm_tmul_coe v (OrderedWienerTensor.pure S w)

set_option maxHeartbeats 800000 in
/-- One recursive realization step agrees with the actual product row on every finite head/tail. -/
theorem step_tmul (n : ℕ)
    (R : OrderedWienerTensor.HilbertPower (TimeSpace S) n →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S n) 2 (timePi n))
    (h : TimeSpace S) (u : OrderedWienerTensor.Power (TimeSpace S) n) :
    step S n R (headTensor S n h u) =
      Lp.compMeasurePreserving (split n) (measurePreserving_split n)
        (TensorCompletion.mapLp (HilbertStepEnergy.timeMeasure.prod (timePi n))
          (collapse S n).toLinearIsometry
          (TensorLpProduct.row HilbertStepEnergy.timeMeasure (timePi n) h
            (R (u : OrderedWienerTensor.HilbertPower (TimeSpace S) n)))) := by
  let M := TensorProduct.mapIsometry (LinearIsometry.id : TimeSpace S →ₗᵢ[ℝ] TimeSpace S)
    (R.comp (Completion.toComplₗᵢ : OrderedWienerTensor.Power (TimeSpace S) n →ₗᵢ[ℝ]
      OrderedWienerTensor.HilbertPower (TimeSpace S) n))
  change Lp.compMeasurePreserving (split n) (measurePreserving_split n)
    (TensorCompletion.mapLp _ (collapse S n).toLinearIsometry
      (TensorLpProduct.realize _ _
        (M.completion ((h ⊗ₜ[ℝ] u : TimeSpace S ⊗[ℝ]
          OrderedWienerTensor.Power (TimeSpace S) n) :
            Completion (TimeSpace S ⊗[ℝ] OrderedWienerTensor.Power (TimeSpace S) n))))) = _
  rw [LinearIsometry.completion_apply_coe]
  have hm : M (h ⊗ₜ[ℝ] u) = h ⊗ₜ[ℝ] R (u : OrderedWienerTensor.HilbertPower (TimeSpace S) n) := rfl
  rw [hm, TensorLpProduct.realize_tmul]

/-- The step's actual tuple representative is the head spatial value tensored
with its actual completed tail realization. -/
theorem step_tmul_ae_eq (n : ℕ)
    (R : OrderedWienerTensor.HilbertPower (TimeSpace S) n →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S n) 2 (timePi n))
    (h : TimeSpace S) (u : OrderedWienerTensor.Power (TimeSpace S) n) :
    step S n R (headTensor S n h u) =ᵐ[timePi (n + 1)]
        (fun s ↦ prepend S n (h (s 0))
          (R (u : OrderedWienerTensor.HilbertPower (TimeSpace S) n) (fun i ↦ s i.succ))) := by
  rw [step_tmul]
  have mp := measurePreserving_split n
  let L := (collapse S n).toLinearIsometry
  let q := TensorLpProduct.row HilbertStepEnergy.timeMeasure (timePi n) h
    (R (u : OrderedWienerTensor.HilbertPower (TimeSpace S) n))
  filter_upwards [Lp.coeFn_compMeasurePreserving (TensorCompletion.mapLp _ L q) mp,
    mp.quasiMeasurePreserving.ae_eq_comp (TensorCompletion.mapLp_ae_eq _ L q),
    mp.quasiMeasurePreserving.ae_eq_comp (TensorLpProduct.row_ae_eq
      HilbertStepEnergy.timeMeasure (timePi n) h
      (R (u : OrderedWienerTensor.HilbertPower (TimeSpace S) n)))] with s hs hm hr
  simp only [Function.comp_apply] at hm hr
  rw [hs]
  simp only [Function.comp_apply]
  rw [hm, hr]
  rfl

/-- The actual isometric realization of every deterministic time/spatial tensor power. -/
def realize : (n : ℕ) → OrderedWienerTensor.HilbertPower (TimeSpace S) n →ₗᵢ[ℝ]
    Lp (OrderedWienerTensor.HilbertPower S n) 2 (timePi n)
  | 0 => zero S
  | n + 1 => step S n (realize n)

/-- Scalar order zero has its literal constant representative. -/
theorem realize_zero_ae_eq (h : OrderedWienerTensor.HilbertPower (TimeSpace S) 0) :
    realize S 0 h =ᵐ[timePi 0] (fun _ ↦ (h : OrderedWienerTensor.HilbertPower S 0)) :=
  Lp.coeFn_const 2 (timePi 0) (h : OrderedWienerTensor.HilbertPower S 0)

/-- Every realized pure tensor has exactly the literal spatial-tensor-valued
representative on the original finite tuple of integration times. -/
theorem realize_pure_ae_eq (n : ℕ) (h : Fin n → TimeSpace S) :
    realize S n (OrderedWienerTensor.pureHilbert (TimeSpace S) h) =ᵐ[timePi n]
      (fun s ↦ OrderedWienerTensor.pureHilbert S (fun i ↦ h i (s i))) := by
  induction n with
  | zero => exact realize_zero_ae_eq S _
  | succ n ih =>
    have hs := step_tmul_ae_eq S n (realize S n) (h 0)
      (OrderedWienerTensor.pure (TimeSpace S) (fun i : Fin n ↦ h i.succ))
    have ht := (Measure.quasiMeasurePreserving_snd
      (μ := HilbertStepEnergy.timeMeasure) (ν := timePi n)).ae_eq_comp
        (ih (fun i : Fin n ↦ h i.succ))
    have mp := measurePreserving_split n
    filter_upwards [hs, mp.quasiMeasurePreserving.ae_eq_comp ht] with s hs ht
    simp only [Function.comp_apply] at ht
    change (step S n (realize S n)
      (headTensor S n (h 0)
        (OrderedWienerTensor.pure (TimeSpace S) (fun i : Fin n ↦ h i.succ)))) s = _
    change realize S n (OrderedWienerTensor.pureHilbert (TimeSpace S)
      (fun i : Fin n ↦ h i.succ)) (fun i : Fin n ↦ s i.succ) =
      OrderedWienerTensor.pureHilbert S (fun i : Fin n ↦ h i.succ (s i.succ)) at ht
    rw [hs]
    change prepend S n (h 0 (s 0))
      (realize S n (OrderedWienerTensor.pureHilbert (TimeSpace S)
        (fun i : Fin n ↦ h i.succ)) (fun i : Fin n ↦ s i.succ)) = _
    rw [ht, prepend_pure]
    congr 1
    funext i
    exact Fin.cases rfl (fun j ↦ rfl) i

end PAM.TensorTimePower
