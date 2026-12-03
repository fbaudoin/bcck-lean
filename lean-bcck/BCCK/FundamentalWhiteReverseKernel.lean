module
public import BCCK.WhiteTupleTimeReflection
public import BCCK.FundamentalWhiteJoint
public import BCCK.WienerIsometryTransport

/-! # The actual original white tensor is transposed by temporal reflection -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.FundamentalWhiteReverseKernel
open FundamentalKernel PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ)
  (hsym : ∀ t x y, p t x y = p t y x) (β T : ℝ)

omit [MeasurableSpace X] in
include hsym in
theorem ordered_tuple (n : ℕ) (x y : X) (w : Fin n → ℝ × X) :
    ordered p β T x y (WhiteTupleTimeReflection.tuple 0 T n w) =
      ordered p β T y x (w ∘ Fin.rev) := by
  by_cases hw : ∀ i, (w i).1 ∈ Ioo 0 T
  · have h : WhiteTupleTimeReflection.tuple 0 T n w =
        FundamentalTimeReversal.reverse T (w ∘ Fin.rev) := by
      funext i
      simp only [WhiteTupleTimeReflection.tuple,WhiteTupleTimeReflection.one,
        FundamentalTimeReversal.reverse,Function.comp_apply,Fin.rev_rev,
        TemporalReflection.reflect,ite_eq_left (hw i),zero_add]
    rw [h]
    exact ordered_reverse p hsym β T y x (w ∘ Fin.rev)
  · push Not at hw
    obtain ⟨i,hi⟩ := hw
    have h₁ : ¬ HeatChaosKernel.chronological
        (fun k ↦ (WhiteTupleTimeReflection.tuple 0 T n w k).1) T :=
      fun h ↦ hi ((TemporalReflection.reflect_mem_iff 0 T _).mp (h.2 i))
    have h₂ : ¬ HeatChaosKernel.chronological (fun k ↦ ((w ∘ Fin.rev) k).1) T := by
      intro h
      apply hi
      change 0 < (w i).1 ∧ (w i).1 < T
      simpa only [Function.comp_apply,Fin.rev_rev] using h.2 i.rev
    classical
    simp only [ordered,ite_eq_right h₁,ite_eq_right h₂]

omit [MeasurableSpace X] in
include hsym in
theorem average_tuple (n : ℕ) (x y : X) (w : Fin n → ℝ × X) :
    WhiteTensorAveraging.scalarAverage n (ordered p β T x y) (WhiteTupleTimeReflection.tuple 0 T n w) =
      WhiteTensorAveraging.scalarAverage n (ordered p β T y x) w := by
  classical
  unfold WhiteTensorAveraging.scalarAverage
  congr 1
  trans ∑ e : Equiv.Perm (Fin n), ordered p β T y x (w ∘ ⇑(e * Fin.revPerm (n := n)))
  · apply Finset.sum_congr rfl
    intro e _
    have he : WhiteTupleTimeReflection.tuple 0 T n w ∘ e =
        WhiteTupleTimeReflection.tuple 0 T n (w ∘ e) := rfl
    rw [he]
    exact ordered_tuple p hsym β T n x y (w ∘ e)
  · exact Equiv.sum_comp (Equiv.mulRight (Fin.revPerm (n := n)))
      (fun e ↦ ordered p β T y x (w ∘ e))

variable (μ : Measure X) [SigmaFinite μ]
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hU : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "H₀" => Lp ℝ 2 μ
local notation "E" => TemporalReflection.isometry (H := H₀) 0 T le_rfl
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hU
local notation "W" => WhiteHeatTensor.equivalence μ
local notation "M" => WhiteHeatChainMeasure.tuple μ

theorem reflect_kernel (n : ℕ) (hT : 0 < T) (x y : X) :
    HilbertTensorTransport.symmetricMap E n (K n T hT x y) = K n T hT y x := by
  apply Subtype.ext
  apply (W n).injective
  change W n (HilbertTensorTransport.completedMap E n (K n T hT x y).val) = W n (K n T hT y x).val
  rw [WhiteTupleTimeReflection.tensor μ 0 T le_rfl]
  apply Lp.ext
  let mp := WhiteTupleTimeReflection.tuple_preserving μ 0 T le_rfl n
  have h₁ := Lp.coeFn_compMeasurePreserving (W n (K n T hT x y).val) mp
  have h₂ := mp.quasiMeasurePreserving.ae_eq_comp
    (FundamentalWhiteTensor.kernel_ae μ p β heat r C hr hr1 hC hU n T hT x y)
  have h₃ := FundamentalWhiteTensor.kernel_ae μ p β heat r C hr hr1 hC hU n T hT y x
  filter_upwards [h₁,h₂,h₃] with w ha hb hc
  exact ha.trans (hb.trans ((average_tuple p heat.symmetric β T n x y w).trans hc.symm))

end BCCK.FundamentalWhiteReverseKernel
