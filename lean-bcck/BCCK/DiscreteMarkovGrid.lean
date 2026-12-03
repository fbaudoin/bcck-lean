module
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! # The trajectory law and finite prefix integrals of a discrete Markov grid -/

@[expose] public section
open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 600000

namespace BCCK.DiscreteMarkovGrid

variable {X : Type*} [MeasurableSpace X]

/-- A prefix includes both endpoints, from index zero through index `n`. -/
abbrev Prefix (X : Type*) (n : ℕ) := (i : Finset.Iic n) → X

/-- The state at the right endpoint of a prefix. -/
def last (n : ℕ) (a : Prefix X n) : X := a ⟨n, Finset.mem_Iic.mpr le_rfl⟩

@[fun_prop]
theorem measurable_last (n : ℕ) : Measurable (last (X := X) n) :=
  measurable_pi_apply _

/-- The homogeneous transition reads the last state of each prefix. -/
def step (K : Kernel X X) (n : ℕ) : Kernel (Prefix X n) X :=
  K.comap (last n) (measurable_last n)

instance step_markov (K : Kernel X X) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (step K n) :=
  inferInstanceAs (IsMarkovKernel (K.comap (last n) (measurable_last n)))

/-- The law of the whole grid started at the stated point. -/
def law (K : Kernel X X) [IsMarkovKernel K] (x : X) : Measure (ℕ → X) :=
  Kernel.traj (X := fun _ ↦ X) (step K) 0 (fun _ ↦ x)

instance law_probability (K : Kernel X X) [IsMarkovKernel K] (x : X) :
    IsProbabilityMeasure (law K x) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.traj (X := fun _ ↦ X) (step K) 0 (fun _ ↦ x)))

/-- The law of the grid prefix started at the stated point. -/
def prefixLaw (K : Kernel X X) [IsMarkovKernel K] (x : X) (n : ℕ) :
    Measure (Prefix X n) :=
  Kernel.partialTraj (X := fun _ ↦ X) (step K) 0 n (fun _ ↦ x)

instance prefixLaw_probability (K : Kernel X X) [IsMarkovKernel K] (x : X) (n : ℕ) :
    IsProbabilityMeasure (prefixLaw K x n) :=
  inferInstanceAs (IsProbabilityMeasure
    (Kernel.partialTraj (X := fun _ ↦ X) (step K) 0 n (fun _ ↦ x)))

theorem map_law_prefix (K : Kernel X X) [IsMarkovKernel K] (x : X) (n : ℕ) :
    (law K x).map (frestrictLe n) = prefixLaw K x n :=
  Kernel.traj_map_frestrictLe_apply (X := fun _ ↦ X) (κ := step K) 0 n _

/-- Attach one new state to the right end of a prefix. -/
def append (n : ℕ) (a : Prefix X n) (y : X) : Prefix X (n+1) :=
  IicProdIoc (X := fun _ ↦ X) n (n+1) (a, MeasurableEquiv.piSingleton (X := fun _ ↦ X) n y)

@[simp]
theorem restrict_append (n : ℕ) (a : Prefix X n) (y : X) :
    (frestrictLe₂ (π := fun _ ↦ X) (Nat.le_succ n)) (append n a y) = a := by
  exact congrFun (frestrictLe₂_comp_IicProdIoc (X := fun _ ↦ X) (Nat.le_succ n))
    (a, MeasurableEquiv.piSingleton (X := fun _ ↦ X) n y)

@[simp]
theorem last_append (n : ℕ) (a : Prefix X n) (y : X) :
    last (n+1) (append n a y) = y := by
  simp [last, append, IicProdIoc, MeasurableEquiv.piSingleton]

/-- A one-step prefix integral reads the transition at the old last state. -/
theorem lintegral_one_step (K : Kernel X X) [IsMarkovKernel K] (n : ℕ)
    (a : Prefix X n) {f : Prefix X (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f b ∂Kernel.partialTraj (X := fun _ ↦ X) (step K) n (n+1) a) =
      ∫⁻ y, f (append n a y) ∂K (last n a) := by
  have hg := measurable_IicProdIoc (X := fun _ ↦ X) (m := n) (n := n+1)
  have hq : Measurable (fun z : Prefix X n × ((i : Finset.Ioc n (n+1)) → X) ↦
      f (IicProdIoc (X := fun _ ↦ X) n (n+1) z)) := hf.comp hg
  have hqa : Measurable (fun z : (i : Finset.Ioc n (n+1)) → X ↦
      f (IicProdIoc (X := fun _ ↦ X) n (n+1) (a, z))) :=
    hq.comp (measurable_const.prodMk measurable_id)
  have hp := (MeasurableEquiv.piSingleton (X := fun _ ↦ X) n).measurable
  rw [Kernel.partialTraj_succ_self (X := fun _ ↦ X) (κ := step K) n,
    Kernel.lintegral_map _ hg _ hf, Kernel.lintegral_id_prod hq,
    Kernel.lintegral_map _ hp _ hqa, step, Kernel.comap_apply]; rfl

/-- The law of the next prefix gives the iterated one-step integral. -/
theorem lintegral_prefix_succ (K : Kernel X X) [IsMarkovKernel K] (x : X) (n : ℕ)
    {f : Prefix X (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f b ∂prefixLaw K x (n+1)) =
      ∫⁻ a, ∫⁻ y, f (append n a y) ∂K (last n a) ∂prefixLaw K x n := by
  unfold prefixLaw
  rw [Kernel.partialTraj_succ_eq_comp (X := fun _ ↦ X) (κ := step K) (Nat.zero_le n),
    Kernel.lintegral_comp _ _ _ hf]
  exact lintegral_congr (fun a ↦ lintegral_one_step K n a hf)

theorem lintegral_prefix_zero (K : Kernel X X) [IsMarkovKernel K] (x : X)
    {f : Prefix X 0 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂prefixLaw K x 0) = f (fun _ ↦ x) := by
  simp [prefixLaw, Kernel.id_apply, lintegral_dirac' _ hf]

end BCCK.DiscreteMarkovGrid
