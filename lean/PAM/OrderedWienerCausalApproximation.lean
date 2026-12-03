module

public import PAM.OrderedWienerCausal
public import PAM.ContinuousTimeRows

/-!
# Continuous causal deterministic kernel sections

Left-time finite row approximation constructs the next chronological kernel
from a continuous deterministic past-valued section. Its literal tensor row
and past membership are proved before applying the actual stochastic integral.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped NNReal TensorProduct BigOperators Topology ENNReal

noncomputable section

namespace PAM.OrderedWienerCausal

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The literal continuous last-time tensor section, cut off at the terminal horizon. -/
def continuousRow (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f) :
    Lp (OrderedWienerRows.Value G N n) 2 HilbertStepEnergy.timeMeasure :=
  ContinuousTimeRows.cutoff (fun s ↦ tensorVector G N n y (f s))
    ((tensorVector G N n y).continuous.comp hf) T

/-- The continuous last-time row retains its actual tensor-valued representative. -/
theorem continuousRow_ae_eq (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f) :
    continuousRow G N n T y f hf =ᵐ[HilbertStepEnergy.timeMeasure]
      (Ioc 0 T).indicator (fun s ↦ tensorVector G N n y (f s)) :=
  ContinuousTimeRows.cutoff_ae_eq _ _ _

/-- Continuous sections taking their actual deterministic values in the past
have a last-time row in the proved terminal causal image. -/
theorem continuousRow_mem_rowPast (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) :
    continuousRow G N n T y f hf ∈ RowPast G N n T := by
  apply ContinuousTimeRows.cutoff_mem_of_left_rows _ _ T _ (isClosed_rowPast G N n T)
  intro a b hab hbT
  exact row_mem_rowPast_of_past G N n a b T y hab hbT (f a) (hpast a)

/-- A continuous causal section constructs an actual next ordered kernel whose
literal deterministic last-time row and terminal-past membership are both proved. -/
theorem exists_continuous_kernel (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) :
    ∃ h : OrderedWienerCompletion.Domain G N (n + 1), h ∈ Past G N (n + 1) T ∧
      OrderedWienerRows.realize G N n h = continuousRow G N n T y f hf :=
  continuousRow_mem_rowPast G N n T y f hf hpast

/-- The actually constructed next chronological kernel of a continuous causal section. -/
def continuousKernel (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) : OrderedWienerCompletion.Domain G N (n + 1) :=
  Classical.choose (exists_continuous_kernel G N n T y f hf hpast)

/-- The constructed kernel's membership in the original deterministic terminal past. -/
theorem continuousKernel_mem_past (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) :
    continuousKernel G N n T y f hf hpast ∈ Past G N (n + 1) T :=
  (Classical.choose_spec (exists_continuous_kernel G N n T y f hf hpast)).1

/-- The constructed kernel has exactly the literal deterministic tensor row. -/
theorem realize_continuousKernel (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) :
    OrderedWienerRows.realize G N n (continuousKernel G N n T y f hf hpast) =
      continuousRow G N n T y f hf :=
  (Classical.choose_spec (exists_continuous_kernel G N n T y f hf hpast)).2

/-- Exact deterministic kernel norm, with no stochastic identification premise. -/
theorem norm_continuousKernel (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) :
    ‖continuousKernel G N n T y f hf hpast‖ = ‖continuousRow G N n T y f hf‖ := by
  exact ((OrderedWienerRows.realize G N n).norm_map
    (continuousKernel G N n T y f hf hpast)).symm.trans
      (congrArg norm (realize_continuousKernel G N n T y f hf hpast))

/-- Multiplying an actual causal section by a continuous physical scalar
coefficient retains causality and constructs its original weighted last row. -/
def weightedKernel (n : ℕ) (T : ℝ≥0) (y : V)
    (w : ℝ≥0 → ℝ) (hw : Continuous w)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) : OrderedWienerCompletion.Domain G N (n + 1) :=
  continuousKernel G N n T y (fun s ↦ w s • f s) (hw.smul hf)
    (fun s ↦ (Past G N n s).smul_mem _ (hpast s))

/-- Weighted causal kernels retain terminal deterministic-past membership. -/
theorem weightedKernel_mem_past (n : ℕ) (T : ℝ≥0) (y : V)
    (w : ℝ≥0 → ℝ) (hw : Continuous w)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) :
    weightedKernel G N n T y w hw f hf hpast ∈ Past G N (n + 1) T :=
  continuousKernel_mem_past G N n T y _ _ _

/-- The actual next kernel realizes the original weighted deterministic last-time section. -/
theorem realize_weightedKernel (n : ℕ) (T : ℝ≥0) (y : V)
    (w : ℝ≥0 → ℝ) (hw : Continuous w)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ Past G N n s) :
    OrderedWienerRows.realize G N n (weightedKernel G N n T y w hw f hf hpast) =
      continuousRow G N n T y (fun s ↦ w s • f s) (hw.smul hf) :=
  realize_continuousKernel G N n T y _ _ _

end PAM.OrderedWienerCausal
