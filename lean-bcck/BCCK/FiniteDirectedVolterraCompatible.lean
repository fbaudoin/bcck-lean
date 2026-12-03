module

public import BCCK.FiniteDirectedVolterraSlab
public import BCCK.CausalTruncatedAffineFamily
public import BCCK.FiniteHorizonSqrtGrid

/-! # Compatible finite-space Volterra solutions on an unbounded deterministic grid -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option quotPrecheck false

namespace BCCK.FiniteDirectedVolterraCompatible

open FiniteDirectedVolterraCausality FiniteDirectedVolterraSlab

variable {H Ω V : Type*} [Fintype V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (A : V → V → ℝ) (sig : V → ℝ) (dir : V → H) (hdir : ∀ i, ‖dir i‖ = 1)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "F" => Full (V := V) D
local notation "cut" => horizon (V := V) D
local notation "block" => interval (V := V) D
local notation "lin" => linearUpdate D basis A sig dir hdir
local notation "Tgrid" => FiniteHorizonSqrtGrid.time

omit [CompleteSpace H] [Fintype V] in
theorem horizon_add_interval (a b : ℝ≥0) (hab : a ≤ b) :
    (cut) b = (cut) a + (block) a b := by
  rw [interval_eq_sub D hab]
  abel

omit [CompleteSpace H] [Fintype V] in
theorem horizon_comp_interval (a b : ℝ≥0) (hab : a ≤ b) :
    ((cut) a).comp ((block) a b) = 0 := by
  rw [interval_eq_sub D hab, ContinuousLinearMap.comp_sub, horizon_horizon, horizon_horizon,
    min_eq_left hab, min_self]
  exact sub_self ((cut) a)

omit [CompleteSpace H] [Fintype V] in
theorem interval_comp_horizon (a b : ℝ≥0) (hab : a ≤ b) :
    ((block) a b).comp ((cut) a) = 0 := by
  rw [interval_eq_sub D hab, ContinuousLinearMap.sub_comp, horizon_horizon, horizon_horizon,
    min_eq_right hab, min_self]
  exact sub_self ((cut) a)

omit [CompleteSpace H] [Fintype V] in
theorem interval_idempotent (a b : ℝ≥0) (hab : a ≤ b) :
    ((block) a b).comp ((block) a b) = (block) a b := by
  rw [interval_eq_sub D hab, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.sub_comp, horizon_horizon, horizon_horizon, horizon_horizon, horizon_horizon,
    min_eq_left hab, min_eq_right hab, min_self, min_self]
  exact congrArg ((cut) b - (cut) a - ·) (sub_self ((cut) a)) |>.trans (sub_zero ((cut) b - (cut) a))

theorem causal (a b : ℝ≥0) (hab : a ≤ b) :
    (((cut) a).comp ((lin) b)).comp ((block) a b) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change (cut) a ((lin) b ((block) a b u)) = 0
  have h : (cut) a ((block) a b u) = (cut) a 0 := by
    change (((cut) a).comp ((block) a b)) u = _
    rw [horizon_comp_interval D a b hab, zero_apply, map_zero]
  rw [update_prefix D basis A sig dir hdir a b hab _ _ h, map_zero]

theorem small_on_slab (c : ℝ≥0) (n : ℕ)
    (hsmall : (c:ℝ)*(∑ i, ∑ j, |A i j|) + Real.sqrt c * (∑ i, |sig i|) < 1) :
    ‖((block) ((Tgrid) c n) ((Tgrid) c (n+1))).comp ((lin) ((Tgrid) c (n+1)))‖ < 1 := by
  have hab : (Tgrid) c n ≤ (Tgrid) c (n+1) := FiniteHorizonSqrtGrid.time_mono c n.le_succ
  have hlen : Real.sqrt (((Tgrid) c (n+1):ℝ) - (Tgrid) c n) ≤ Real.sqrt c :=
    Real.sqrt_le_sqrt (FiniteHorizonSqrtGrid.length_le c n)
  have hprod : Real.sqrt (((Tgrid) c (n+1):ℝ) - (Tgrid) c n) * Real.sqrt ((Tgrid) c (n+1):ℝ) ≤ c := by
    calc
      _ = Real.sqrt ((((Tgrid) c (n+1):ℝ) - (Tgrid) c n) * (Tgrid) c (n+1)) :=
        (Real.sqrt_mul (sub_nonneg.mpr (show ((Tgrid) c n:ℝ) ≤ (Tgrid) c (n+1) from hab)) _).symm
      _ ≤ Real.sqrt ((c:ℝ)^2) := Real.sqrt_le_sqrt (FiniteHorizonSqrtGrid.length_mul_endpoint_le c n)
      _ = _ := Real.sqrt_sq c.coe_nonneg
  refine (update_interval_bound D basis A sig dir hdir ((Tgrid) c n) ((Tgrid) c (n+1)) ((Tgrid) c (n+1))
    hab le_rfl).trans_lt ?_
  refine (add_le_add ?_ ?_).trans_lt hsmall
  · exact mul_le_mul_of_nonneg_right hprod
      (Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ abs_nonneg (A i j))))
  · exact mul_le_mul_of_nonneg_right hlen (Finset.sum_nonneg (fun i _ ↦ abs_nonneg (sig i)))

/-- Compatible solutions retain the original affine equation on each actual horizon. -/
theorem exists_compatible (c : ℝ≥0) (f : ℝ≥0 → Scalar)
    (hf : ∀ T, (f T).val =ᵐ[ν] FiniteHorizonScalarProcessL2.clip T (fun _ _ ↦ 1))
    (hsmall : (c:ℝ)*(∑ i, ∑ j, |A i j|) + Real.sqrt c * (∑ i, |sig i|) < 1) :
    ∃ u : ℕ → F,
      (∀ n, FiniteDirectedVolterraPath.IsFixed D basis A sig dir hdir ((Tgrid) c n) (f ((Tgrid) c n)) (u n)) ∧
      (∀ n m, n ≤ m → (cut) ((Tgrid) c n) (u m) = u n) := by
  let Pn : ℕ → F →L[ℝ] F := fun n ↦ (cut) ((Tgrid) c n)
  let Qn : ℕ → F →L[ℝ] F := fun n ↦ (block) ((Tgrid) c n) ((Tgrid) c (n+1))
  let Ln : ℕ → F →L[ℝ] F := fun n ↦ (lin) ((Tgrid) c n)
  let fn : ℕ → F := fun n _ ↦ f ((Tgrid) c n)
  have hle (n : ℕ) : (Tgrid) c n ≤ (Tgrid) c (n+1) := FiniteHorizonSqrtGrid.time_mono c n.le_succ
  have hzero : Pn 0 = 0 := by simp [Pn, horizon_zero]
  have hftr (a T : ℝ≥0) (ha : a ≤ T) (u : F) :
      (cut) a ((fun _ ↦ f T) + (lin) T u) = (fun _ ↦ f a) + (lin) a u := by
    rw [map_add, update_prefix D basis A sig dir hdir a T ha u u rfl]
    congr 1
    funext i
    exact GivenVolterraFieldRestriction.output_prefix D T a ha _ _
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (hf T) (hf a) (ae_of_all _ (fun _ _ _ ↦ rfl))
  have htr (n : ℕ) (x : F) : Pn n (fn (n+1) + Ln (n+1) x) = Pn n (fn n + Ln n x) :=
    (hftr _ _ (hle n) x).trans (hftr _ _ le_rfl x).symm
  obtain ⟨u, hU, hfix, hcompat⟩ := CausalTruncatedAffineFamily.exists_compatible Ln Pn Qn fn hzero
    (fun n ↦ horizon_add_interval D _ _ (hle n))
    (fun n ↦ horizon_comp_interval D _ _ (hle n))
    (fun n ↦ interval_comp_horizon D _ _ (hle n))
    (fun n ↦ interval_idempotent D _ _ (hle n))
    htr (fun n ↦ causal D basis A sig dir hdir _ _ (hle n))
    (fun n ↦ small_on_slab D basis A sig dir hdir c n hsmall)
  refine ⟨u, ?_, ?_⟩
  · intro n i
    have he := (hfix n).trans (hftr ((Tgrid) c n) ((Tgrid) c n) le_rfl (u n))
    simpa only [Pi.add_apply, add_assoc, linearUpdate_apply, stochastic_apply] using congrFun he i
  · intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact hU n
    | succ m hnm ih =>
      have hP : (Pn n).comp (Pn m) = Pn n := by
        unfold Pn
        rw [horizon_horizon, min_eq_left (FiniteHorizonSqrtGrid.time_mono c hnm)]
      change Pn n (u (m+1)) = u n
      rw [← ih, ← hcompat m]
      exact (congrFun (congrArg DFunLike.coe hP) (u (m+1))).symm

end BCCK.FiniteDirectedVolterraCompatible
