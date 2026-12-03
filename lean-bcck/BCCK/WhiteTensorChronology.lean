module

public import BCCK.WhiteTensorAveraging
public import PAM.TensorTimeChronological

/-! # Chronological support in the actual original scalar white tensor realization

Measurable restriction is a genuine bounded operator on original tuple-L².
On chronological tensors its literal factorial average recovers the original
vector after restriction, so the average is injective on this closed subspace.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.WhiteTensorChronology
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "T" => WhiteNoiseSpace.Space μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "E" => WhiteHeatTensor.equivalence μ

/-- Strict chronology of the actual original physical time coordinates. -/
def chamber (k : ℕ) : Set (Fin k → ℝ × X) := {w | StrictMono (fun i ↦ (w i).1)}

/-- The original strict chronological region is measurable, without spatial topology assumptions. -/
theorem measurableSet_chamber (k : ℕ) : MeasurableSet (chamber (X := X) k) := by
  change MeasurableSet {w : Fin k → ℝ × X | ∀ i j, i < j → (w i).1 < (w j).1}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (fun j ↦
    MeasurableSet.iInter (fun (_h : i < j) ↦ measurableSet_lt (by fun_prop) (by fun_prop))))

/-- Actual chronological restriction of original tuple-L² classes. -/
def cut (k : ℕ) : Lp ℝ 2 (P k) →L[ℝ] Lp ℝ 2 (P k) :=
  PAM.TensorTimeChronological.restrict (P k) (chamber k) (measurableSet_chamber k)

/-- The actual original completed tensors with chronological physical representatives. -/
def supported (k : ℕ) : Submodule ℝ (HilbertPower T k) :=
  LinearMap.ker (((cut μ k).comp (E k).toLinearIsometry.toContinuousLinearMap).toLinearMap -
    (E k).toLinearIsometry.toContinuousLinearMap.toLinearMap)

/-- This exact chronological subspace is closed in the original Hilbert tensor norm. -/
theorem isClosed_supported (k : ℕ) : IsClosed (supported μ k : Set (HilbertPower T k)) := by
  change IsClosed {f | cut μ k (E k f) - E k f = 0}
  simp only [sub_eq_zero]
  apply isClosed_eq <;> fun_prop

/-- Exact physical a.e. characterization, retaining the original tuple measure. -/
theorem mem_supported_iff (k : ℕ) (f : HilbertPower T k) :
    f ∈ supported μ k ↔ ∀ᵐ w ∂P k, ¬ StrictMono (fun i ↦ (w i).1) → E k f w = 0 := by
  change cut μ k (E k f) - E k f = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro he
    have h := PAM.TensorTimeChronological.restrict_ae_eq (P k) (chamber k)
      (measurableSet_chamber k) (E k f)
    change cut μ k (E k f) =ᵐ[P k] _ at h
    rw [he] at h
    filter_upwards [h] with w hw hnot
    exact hw.trans (Set.indicator_of_notMem hnot _)
  · intro hf
    apply Lp.ext
    filter_upwards [PAM.TensorTimeChronological.restrict_ae_eq (P k) (chamber k)
      (measurableSet_chamber k) (E k f), hf] with w hw hf
    change cut μ k (E k f) w = E k f w
    change cut μ k (E k f) w = _ at hw
    rw [hw]
    by_cases hc : w ∈ chamber k
    · exact Set.indicator_of_mem hc _
    · rw [Set.indicator_of_notMem hc, hf hc]

/-- Two strictly increasing orderings of distinct real slots must use the same permutation. -/
theorem strictMono_permutation_eq_one {k : ℕ} (s : Fin k → ℝ) (hs : StrictMono s)
    (q : Equiv.Perm (Fin k)) (hq : StrictMono (s ∘ q)) : q = 1 := by
  have h1 := HeatChaosKernel.permutation_eq_sort s 1 (by simpa using hs)
  exact (HeatChaosKernel.permutation_eq_sort s q hq).trans h1.symm

/-- Restricting the actual completed average recovers exactly 1/k! of the original chronological tensor. -/
theorem cut_average (k : ℕ) (f : HilbertPower T k) (hf : f ∈ supported μ k) :
    cut μ k (E k (average T k f)) = (k.factorial : ℝ)⁻¹ • E k f := by
  classical
  have hsupport := (mem_supported_iff μ k f).mp hf
  have hperm (q : Equiv.Perm (Fin k)) : ∀ᵐ w ∂P k,
      ¬ StrictMono (fun i ↦ (w (q i)).1) → E k f (w ∘ q) = 0 := by
    have hm : MeasurePreserving (FiniteProductL2Tensor.coordinatePermutation q.symm) (P k) (P k) :=
      FiniteProductL2Tensor.measurePreserving_permutation (WhiteHeatChainMeasure.base μ) q.symm
    have he := hm.quasiMeasurePreserving.ae hsupport
    simpa only [Function.comp_apply, FiniteProductL2Tensor.coordinatePermutation_apply,
      Equiv.symm_symm] using he
  have hall := ae_all_iff.mpr hperm
  apply Lp.ext
  filter_upwards [PAM.TensorTimeChronological.restrict_ae_eq (P k) (chamber k)
      (measurableSet_chamber k) (E k (average T k f)),
    WhiteTensorAveraging.average_ae μ k f (E k f) (Filter.Eventually.of_forall (fun _ ↦ rfl)),
    Lp.coeFn_smul ((k.factorial : ℝ)⁻¹) (E k f), hsupport, hall] with w hcut havg hsm hf hall
  change cut μ k (E k (average T k f)) w = ((k.factorial : ℝ)⁻¹ • E k f) w
  change cut μ k (E k (average T k f)) w = _ at hcut
  rw [hcut, hsm]
  change (chamber k).indicator (E k (average T k f)) w = (k.factorial : ℝ)⁻¹ * E k f w
  by_cases hc : w ∈ chamber k
  · rw [Set.indicator_of_mem hc, havg]
    unfold WhiteTensorAveraging.scalarAverage
    congr 1
    have hs : (∑ q : Equiv.Perm (Fin k), E k f (w ∘ q)) = E k f (w ∘ (1 : Equiv.Perm (Fin k))) := by
      apply Finset.sum_eq_single 1
      · intro q _ hq
        apply hall q
        intro hm
        exact hq (strictMono_permutation_eq_one (fun i ↦ (w i).1) hc q hm)
      · simp
    simpa only [Equiv.Perm.coe_one, Function.comp_id] using hs
  · rw [Set.indicator_of_notMem hc, hf hc, mul_zero]

/-- Genuine completed tensor averaging is injective on the actual chronological subspace. -/
theorem average_injective (k : ℕ) (f g : HilbertPower T k)
    (hf : f ∈ supported μ k) (hg : g ∈ supported μ k)
    (he : average T k f = average T k g) : f = g := by
  have h := congrArg (fun v ↦ cut μ k (E k v)) he
  rw [cut_average μ k f hf, cut_average μ k g hg] at h
  apply (E k).injective
  have hc : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h' := congrArg (fun v : Lp ℝ 2 (P k) ↦ (k.factorial : ℝ) • v) h
  simpa only [smul_smul, mul_inv_cancel₀ hc, one_smul] using h'

end BCCK.WhiteTensorChronology
