module

public import BCCK.PositiveTimeL2Equivalence
public import BCCK.FiniteProductL2Tensor

/-! # Original finite positive-time L² equivalence

Actual coordinatewise measure-preserving transports identify the original real
positive-time Pi measure and original NNReal Pi measure. Zero is handled a.e.;
no allpoint inverse outside positive time or temporal delta is asserted.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.PositiveTimePiL2Equivalence

def realMeasure (n : ℕ) := FiniteProductL2Tensor.tupleMeasure TemporalNoise.timeMeasure n
instance realMeasure_sigmaFinite (n : ℕ) : SigmaFinite (realMeasure n) := by
  unfold realMeasure
  infer_instance

def nnMeasure (n : ℕ) := FiniteProductL2Tensor.tupleMeasure PAM.HilbertStepEnergy.timeMeasure n
def toReal (n : ℕ) (s : Fin n → ℝ≥0) : Fin n → ℝ := fun i ↦ s i
def toNN (n : ℕ) (s : Fin n → ℝ) : Fin n → ℝ≥0 := fun i ↦ (s i).toNNReal

theorem measurePreserving_toReal (n : ℕ) :
    MeasurePreserving (toReal n) (nnMeasure n) (realMeasure n) :=
  measurePreserving_pi (fun _ : Fin n ↦ PAM.HilbertStepEnergy.timeMeasure)
    (fun _ : Fin n ↦ TemporalNoise.timeMeasure)
    (fun _ ↦ PositiveTimeL2Equivalence.measurePreserving_coe)

theorem measurePreserving_toNN (n : ℕ) : MeasurePreserving (toNN n) (realMeasure n) (nnMeasure n) :=
  measurePreserving_pi (fun _ : Fin n ↦ TemporalNoise.timeMeasure)
    (fun _ : Fin n ↦ PAM.HilbertStepEnergy.timeMeasure)
    (fun _ ↦ PositiveTimeL2Equivalence.measurePreserving_toNNReal)

theorem positive_ae (n : ℕ) : ∀ᵐ s ∂realMeasure n, ∀ i : Fin n, 0 < s i :=
  Filter.eventually_all.mpr (fun i ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ TemporalNoise.timeMeasure) i).ae
      (ae_restrict_mem measurableSet_Ioi))

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]

def forward (n : ℕ) : Lp H 2 (nnMeasure n) →ₗᵢ[ℝ] Lp H 2 (realMeasure n) :=
  Lp.compMeasurePreservingₗᵢ ℝ (toNN n) (measurePreserving_toNN n)

def backward (n : ℕ) : Lp H 2 (realMeasure n) →ₗᵢ[ℝ] Lp H 2 (nnMeasure n) :=
  Lp.compMeasurePreservingₗᵢ ℝ (toReal n) (measurePreserving_toReal n)

theorem forward_backward (n : ℕ) (g : Lp H 2 (realMeasure n)) :
    forward H n (backward H n g) = g := by
  apply Lp.ext
  have hb := (measurePreserving_toNN n).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving g (measurePreserving_toReal n))
  filter_upwards [Lp.coeFn_compMeasurePreserving (backward H n g) (measurePreserving_toNN n),
    hb, positive_ae n] with s hs hb hpos
  simp only [Function.comp_apply] at hb
  have hi : toReal n (toNN n s) = s := by
    funext i
    exact Real.coe_toNNReal (s i) (hpos i).le
  exact hs.trans (hb.trans (congrArg g hi))

def equivalence (n : ℕ) : Lp H 2 (nnMeasure n) ≃ₗᵢ[ℝ] Lp H 2 (realMeasure n) :=
  LinearIsometryEquiv.ofSurjective (forward H n) (fun g ↦ ⟨backward H n g, forward_backward H n g⟩)

theorem equivalence_ae (n : ℕ) (g : Lp H 2 (nnMeasure n)) :
    equivalence H n g =ᵐ[realMeasure n] (fun s ↦ g (toNN n s)) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_toNN n)

theorem symm_eq_backward (n : ℕ) (g : Lp H 2 (realMeasure n)) :
    (equivalence H n).symm g = backward H n g := by
  apply (equivalence H n).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (forward_backward H n g).symm

theorem equivalence_symm_ae (n : ℕ) (g : Lp H 2 (realMeasure n)) :
    (equivalence H n).symm g =ᵐ[nnMeasure n] (fun s ↦ g (toReal n s)) := by
  rw [symm_eq_backward]
  exact Lp.coeFn_compMeasurePreserving g (measurePreserving_toReal n)
end BCCK.PositiveTimePiL2Equivalence
