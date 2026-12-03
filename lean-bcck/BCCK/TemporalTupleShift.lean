module
public import BCCK.TemporalExtension
public import BCCK.TemporalWindowTensor
public import BCCK.L2ZeroExtension

/-! # Actual finite temporal tensor shift with literal cutoffs in every slot -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.TemporalTupleShift
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (a : ℝ) (ha : 0 ≤ a)
local notation "V" => TemporalNoise.Space H
local notation "ν" => TemporalNoise.timeMeasure
local notation "M" => PositiveTimePiL2Equivalence.realMeasure
local notation "F" => TemporalTensorRealization.equivalence H
local notation "J" => TemporalExtension.shift (H := H) a ha

/-- Every shifted time coordinate is strictly after the elapsed time. -/
def window (n : ℕ) : Set (Fin n → ℝ) := TemporalWindowTensor.window (Ioi a) n

theorem measurableSet_window (n : ℕ) : MeasurableSet (window a n) :=
  TemporalWindowTensor.measurableSet_window (Ioi a) measurableSet_Ioi n

/-- Subtract the same elapsed time from every chronological slot. -/
def lag (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ x i - a

include ha in
/-- Literal shift of the true restricted product measure to the original positive-time product. -/
theorem preserving (n : ℕ) : MeasurePreserving (lag a n) ((M n).restrict (window a n)) (M n) := by
  have hw : window a n = Set.univ.pi (fun _ ↦ Ioi a) := by ext x; simp [window,TemporalWindowTensor.window]
  rw [hw, show M n = Measure.pi (fun _ : Fin n ↦ ν) from rfl, Measure.restrict_pi_pi]
  exact measurePreserving_pi (fun _ : Fin n ↦ (ν).restrict (Ioi a)) (fun _ : Fin n ↦ ν)
    (fun _ ↦ TemporalExtension.lag_preserving_original a ha)

/-- The true tensor shift is represented by all-slot translation extended by zero. -/
def translate (n : ℕ) : Lp (HilbertPower H n) 2 (M n) →ₗᵢ[ℝ] Lp (HilbertPower H n) 2 (M n) :=
  (L2ZeroExtension.extension (μ := M n) (window a n) (measurableSet_window a n)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (lag a n) (preserving a ha n))

/-- The promoted map retains the exact literal cutoff and shifted tuple representative. -/
theorem translate_ae (n : ℕ) (u : Lp (HilbertPower H n) 2 (M n)) :
    translate (H := H) a ha n u =ᵐ[M n] (window a n).indicator (fun x ↦ u (lag a n x)) := by
  let h := preserving a ha n
  let f := Lp.compMeasurePreserving (lag a n) h u
  change L2ZeroExtension.extension (μ := M n) (window a n) (measurableSet_window a n) f =ᵐ[M n] _
  have hlag := (ae_restrict_iff' (measurableSet_window a n)).mp (Lp.coeFn_compMeasurePreserving u h)
  filter_upwards [L2ZeroExtension.extension_ae (μ := M n) (window a n) (measurableSet_window a n) f,hlag]
    with x hx ht
  rw [hx]
  by_cases hw : x ∈ window a n
  · rw [indicator_of_mem hw,indicator_of_mem hw]
    exact ht hw
  · rw [indicator_of_notMem hw,indicator_of_notMem hw]

/-- Completed slotwise transport agrees with the original translated L² field. -/
theorem tensor (n : ℕ) (u : HilbertPower V n) :
    F n (HilbertTensorTransport.completedMap J n u) = translate (H := H) a ha n (F n u) := by
  let L := (F n).toLinearIsometry.toContinuousLinearMap.comp
    (HilbertTensorTransport.completedMap J n).toContinuousLinearMap
  let R := (translate (H := H) a ha n).toContinuousLinearMap.comp
    (F n).toLinearIsometry.toContinuousLinearMap
  have he := continuousLinearMap_ext_pure V L R (fun f ↦ by
    change F n (HilbertTensorTransport.completedMap J n (pureHilbert V f)) =
      translate (H := H) a ha n (F n (pureHilbert V f))
    rw [HilbertTensorTransport.completedMap_pure]
    have hshift (i : Fin n) := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ ν) i).ae
      (TemporalExtension.shift_ae a ha (f i))
    have hf := (ae_restrict_iff' (measurableSet_window a n)).mp
      ((preserving a ha n).quasiMeasurePreserving.ae_eq_comp
        (TemporalTensorRealization.equivalence_pure_ae H n f))
    apply Lp.ext
    filter_upwards [TemporalTensorRealization.equivalence_pure_ae H n (fun i ↦ J (f i)),
      translate_ae a ha n (F n (pureHilbert V f)), ae_all_iff.mpr hshift, hf] with x hx ht hs hf
    rw [hx,ht]
    by_cases hx' : x ∈ window a n
    · rw [indicator_of_mem hx']
      calc
        _ = pureHilbert H (fun i ↦ (f i) (lag a n x i)) := by
          congr 1
          funext i
          exact (hs i).trans (indicator_of_mem (hx' i) _)
        _ = _ := (hf hx').symm
    · rw [indicator_of_notMem hx']
      change ¬ (∀ i : Fin n, x i ∈ Ioi a) at hx'
      push Not at hx'
      obtain ⟨i,hi⟩ := hx'
      exact TemporalWindowTensor.pure_zero_at H n _ i ((hs i).trans (indicator_of_notMem hi _)))
  exact congrArg (fun map ↦ map u) he

/-- Literal original shifted tuple sections for every completed temporal tensor. -/
theorem tensor_ae (n : ℕ) (u : HilbertPower V n) :
    F n (HilbertTensorTransport.completedMap J n u) =ᵐ[M n]
      (window a n).indicator (fun x ↦ F n u (lag a n x)) := by
  rw [tensor]
  exact translate_ae a ha n (F n u)
end BCCK.TemporalTupleShift
