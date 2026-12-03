module

public import BCCK.GivenVolterraState
public import BCCK.GivenTimeVolterraPhysical
public import BCCK.GivenPredictableDirection
public import BCCK.FiniteVolterraAffine

/-! # A finite signed predictable fixed point gives the literal continuous component equations -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option quotPrecheck false

namespace BCCK.FiniteDirectedVolterraPath

variable {H Ω V : Type*} [Fintype V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (A : V → V → ℝ) (sig : V → ℝ) (dir : V → H) (hdir : ∀ i, ‖dir i‖ = 1)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "Input" => GivenChronologicalCreation.Target D
local notation "J" => GivenTimeVolterra.process D
local notation "I" => GivenItoVolterra.process D basis
local notation "Cl" => FiniteHorizonScalarProcessL2.clip
local notation "R" => FiniteVolterraAffine.row A
local notation "E" => GivenPredictableDirection.embed D

def input (u : V → Scalar) (i : V) : Input :=
  sig i • E (dir i) (hdir i) (u i)

def path (u : V → Scalar) (i : V) : ℝ≥0 → Ω → ℝ :=
  GivenVolterraState.process D basis (R i u) (input D sig dir hdir u i)

def IsFixed (T : ℝ≥0) (f : Scalar) (u : V → Scalar) : Prop :=
  ∀ i, u i = f + GivenTimeVolterraLinear.operator D T (R i u) +
    GivenItoVolterraLinear.operator D basis T (input D sig dir hdir u i)

theorem state_ae (T : ℝ≥0) (f : Scalar) (u : V → Scalar)
    (hf : f.val =ᵐ[ν] Cl T (fun _ _ ↦ 1)) (hu : IsFixed D basis A sig dir hdir T f u)
    (i : V) :
    (u i).val =ᵐ[ν] Cl T (path D basis A sig dir hdir u i) :=
  GivenVolterraState.clipped_eq D basis T f (u i) (R i u) (input D sig dir hdir u i) hf (hu i)

theorem input_ae (T : ℝ≥0) (f : Scalar) (u : V → Scalar)
    (hf : f.val =ᵐ[ν] Cl T (fun _ _ ↦ 1)) (hu : IsFixed D basis A sig dir hdir T f u)
    (i : V) :
    (input D sig dir hdir u i).val =ᵐ[ν] (fun q ↦
      (sig i * Cl T (path D basis A sig dir hdir u i) q) • dir i) := by
  have hDir : (E (dir i) (hdir i) (u i)).val =ᵐ[ν]
      (fun q ↦ Cl T (path D basis A sig dir hdir u i) q • dir i) :=
    (GivenPredictableDirection.embed_ae D (dir i) (hdir i) (u i)).trans
      ((state_ae D basis A sig dir hdir T f u hf hu i).fun_comp (fun x : ℝ ↦ x • dir i))
  exact (Lp.coeFn_smul (sig i) (E (dir i) (hdir i) (u i)).val).trans
    ((hDir.const_smul (sig i)).trans
      (ae_of_all _ (fun q ↦ smul_smul (sig i) (Cl T (path D basis A sig dir hdir u i) q) (dir i))))

theorem drift_ae_all (T : ℝ≥0) (f : Scalar) (u : V → Scalar)
    (hf : f.val =ᵐ[ν] Cl T (fun _ _ ↦ 1)) (hu : IsFixed D basis A sig dir hdir T f u)
    (i : V) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, J (R i u) t ω = ∫ s in Ioc (0:ℝ) (t:ℝ),
      ∑ j, A i j * path D basis A sig dir hdir u j s.toNNReal ω := by
  classical
  apply GivenTimeVolterraPhysical.process_ae_all D T (R i u)
    (fun t ω ↦ ∑ j, A i j * path D basis A sig dir hdir u j t ω)
  refine (GivenTimeVolterra.represent_ae D _).symm.trans ?_
  rw [FiniteVolterraAffine.row_apply]
  change (↑(∑ j, A i j • u j : Scalar) : Lp ℝ 2 ν) =ᵐ[ν] _
  rw [Submodule.coe_sum]
  exact FiniteHorizonScalarClassSum.linear_sum P T (A i) (fun j ↦ (u j).val)
    (path D basis A sig dir hdir u) (state_ae D basis A sig dir hdir T f u hf hu)

/-- The same scalar product classes realize a genuine continuous signed component solution
on a common original full-measure event. -/
theorem solution (T : ℝ≥0) (f : Scalar) (u : V → Scalar)
    (hf : f.val =ᵐ[ν] Cl T (fun _ _ ↦ 1)) (hu : IsFixed D basis A sig dir hdir T f u) :
    (∀ i ω, Continuous (fun t ↦ path D basis A sig dir hdir u i t ω)) ∧
    (∀ i, StronglyAdapted D.filtration (path D basis A sig dir hdir u i)) ∧
    (∀ i, (input D sig dir hdir u i).val =ᵐ[ν]
      (fun q ↦ (sig i * Cl T (path D basis A sig dir hdir u i) q) • dir i)) ∧
    (∀ᵐ ω ∂P, ∀ i, path D basis A sig dir hdir u i 0 ω = 1 ∧ ∀ t ≤ T,
      path D basis A sig dir hdir u i t ω =
        1 + (∫ s in Ioc (0:ℝ) (t:ℝ), ∑ j, A i j * path D basis A sig dir hdir u j s.toNNReal ω) +
          I (input D sig dir hdir u i) t ω) := by
  refine ⟨fun i ↦ GivenVolterraState.continuous_path D basis (R i u) (input D sig dir hdir u i),
    fun i ↦ GivenVolterraState.adapted D basis (R i u) (input D sig dir hdir u i),
    input_ae D basis A sig dir hdir T f u hf hu, ae_all_iff.mpr (fun i ↦ ?_)⟩
  filter_upwards [GivenVolterraState.starts_one D basis (R i u) (input D sig dir hdir u i),
    drift_ae_all D basis A sig dir hdir T f u hf hu i] with ω h₀ hJ
  refine ⟨h₀, fun t ht ↦ ?_⟩
  change 1 + J (R i u) t ω + I (input D sig dir hdir u i) t ω = _
  rw [hJ t ht]

end BCCK.FiniteDirectedVolterraPath
