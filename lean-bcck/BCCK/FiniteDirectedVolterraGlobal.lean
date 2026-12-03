module

public import BCCK.FiniteDirectedVolterraCompatible

/-! # A single adapted signed continuous path on the original probability space -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
set_option quotPrecheck false

namespace BCCK.FiniteDirectedVolterraGlobal

open FiniteDirectedVolterraCausality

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
local notation "R" => FiniteVolterraAffine.row A
local notation "J" => GivenTimeVolterra.process D
local notation "I" => GivenItoVolterra.process D basis
local notation "Cl" => FiniteHorizonScalarProcessL2.clip
local notation "st" => FiniteDirectedVolterraPath.path D basis A sig dir hdir
local notation "inp" => FiniteDirectedVolterraPath.input D sig dir hdir
local notation "Tgrid" => FiniteHorizonSqrtGrid.time

theorem state_prefix (a : ℝ≥0) (u v : F) (hu : (cut) a u = (cut) a v) :
    ∀ᵐ ω ∂P, ∀ i s, s ≤ a → (st) u i s ω = (st) v i s ω := by
  apply ae_all_iff.mpr
  intro i
  have hr := congrArg (R i) hu
  rw [row_horizon, row_horizon] at hr
  have hrow := GivenTimeVolterraPrefix.process_congr D (R i u) (R i v) a
    (prefix_ae D a _ _ hr)
  have hnoise := GivenItoVolterraPrefix.process_congr D basis ((inp) u i) ((inp) v i) a
    (noise_prefix_ae D sig dir hdir a i _ _ (congrFun hu i))
  filter_upwards [hrow, hnoise] with ω hJ hI
  intro s hs
  simp only [FiniteDirectedVolterraPath.path, GivenVolterraState.process, hJ s hs, hI s hs]

def index (c : ℝ≥0) (hc : 0 < c) (s : ℝ≥0) : ℕ :=
  Nat.find (FiniteHorizonSqrtGrid.exists_time_gt c hc s)

theorem index_spec (c : ℝ≥0) (hc : 0 < c) (s : ℝ≥0) :
    s < (Tgrid) c (index c hc s) := Nat.find_spec (FiniteHorizonSqrtGrid.exists_time_gt c hc s)

def patch (c : ℝ≥0) (hc : 0 < c) (u : ℕ → F) (i : V) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (st) (u (index c hc s)) i s ω

theorem patch_adapted (c : ℝ≥0) (hc : 0 < c) (u : ℕ → F) (i : V) :
    StronglyAdapted D.filtration (patch D basis A sig dir hdir c hc u i) :=
  fun s ↦ GivenVolterraState.adapted D basis (R i (u (index c hc s)))
    ((inp) (u (index c hc s)) i) s

theorem all_patch_agrees (c : ℝ≥0) (hc : 0 < c) (u : ℕ → F)
    (hcompat : ∀ n m, n ≤ m → (cut) ((Tgrid) c n) (u m) = u n) :
    ∀ᵐ ω ∂P, ∀ n i s, s ≤ (Tgrid) c n →
      patch D basis A sig dir hdir c hc u i s ω = (st) (u n) i s ω := by
  have hAE : ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m →
      ∀ i s, s ≤ (Tgrid) c n → (st) (u m) i s ω = (st) (u n) i s ω := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hnm : n ≤ m
    · have hh : (cut) ((Tgrid) c n) (u m) = (cut) ((Tgrid) c n) (u n) :=
        (hcompat n m hnm).trans (hcompat n n le_rfl).symm
      filter_upwards [state_prefix D basis A sig dir hdir ((Tgrid) c n) (u m) (u n) hh] with ω hω
      exact fun _ ↦ hω
    · exact ae_of_all _ (fun _ h ↦ (hnm h).elim)
  filter_upwards [hAE] with ω hω
  intro n i s hs
  let m := index c hc s
  by_cases h : n ≤ m
  · exact hω n m h i s hs
  · exact (hω m n (Nat.le_of_not_ge h) i s (index_spec c hc s).le).symm

theorem patch_continuous_ae (c : ℝ≥0) (hc : 0 < c) (u : ℕ → F)
    (hcompat : ∀ n m, n ≤ m → (cut) ((Tgrid) c n) (u m) = u n) :
    ∀ᵐ ω ∂P, ∀ i, Continuous (fun s ↦ patch D basis A sig dir hdir c hc u i s ω) := by
  filter_upwards [all_patch_agrees D basis A sig dir hdir c hc u hcompat] with ω hω
  intro i
  apply continuous_iff_continuousAt.mpr
  intro s
  let n := index c hc s
  have hC := GivenVolterraState.continuous_path D basis (R i (u n)) ((inp) (u n) i) ω
  apply hC.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (index_spec c hc s)] with r hr
  exact hω n i r hr.le

theorem patch_clip_ae (c : ℝ≥0) (hc : 0 < c) (u : ℕ → F)
    (hcompat : ∀ n m, n ≤ m → (cut) ((Tgrid) c n) (u m) = u n)
    (n : ℕ) (i : V) :
    Cl ((Tgrid) c n) (patch D basis A sig dir hdir c hc u i) =ᵐ[ν] Cl ((Tgrid) c n) ((st) (u n) i) := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  filter_upwards [Measure.quasiMeasurePreserving_snd (μ := PAM.HilbertStepEnergy.timeMeasure)
    |>.ae (all_patch_agrees D basis A sig dir hdir c hc u hcompat)] with q hq
  by_cases hwin : q ∈ Ioc 0 ((Tgrid) c n) ×ˢ (univ : Set Ω)
  · simp only [FiniteHorizonScalarProcessL2.clip, indicator_of_mem hwin]
    exact hq n i q.1 hwin.1.2
  · simp only [FiniteHorizonScalarProcessL2.clip, indicator_of_notMem hwin]

include hdir in
/-- A global signed field has the same physical integrands on an unbounded family
of finite horizons, with one full event for all samplewise component equations. -/
theorem exists_solution (c : ℝ≥0) (hc : 0 < c) (f : ℝ≥0 → Scalar)
    (hf : ∀ T, (f T).val =ᵐ[ν] Cl T (fun _ _ ↦ 1))
    (hsmall : (c:ℝ)*(∑ i, ∑ j, |A i j|) + Real.sqrt c * (∑ i, |sig i|) < 1) :
    ∃ U : V → ℝ≥0 → Ω → ℝ,
    ∃ g : ℕ → V → GivenChronologicalCreation.Target D,
      (∀ᵐ ω ∂P, ∀ i, Continuous (fun s ↦ U i s ω)) ∧
      (∀ i, StronglyAdapted D.filtration (U i)) ∧
      (∀ n i, (g n i).val =ᵐ[ν] fun q ↦ (sig i * Cl ((Tgrid) c n) (U i) q) • dir i) ∧
      (∀ᵐ ω ∂P, ∀ n i, U i 0 ω = 1 ∧ ∀ s ≤ (Tgrid) c n,
        U i s ω = 1 +
          (∫ r in Ioc (0:ℝ) (s:ℝ), ∑ j, A i j * U j r.toNNReal ω) + (I) (g n i) s ω) := by
  obtain ⟨u, hu, hcompat⟩ :=
    FiniteDirectedVolterraCompatible.exists_compatible D basis A sig dir hdir c f hf hsmall
  let U := patch D basis A sig dir hdir c hc u
  let g := fun n i ↦ (inp) (u n) i
  refine ⟨U, g, patch_continuous_ae D basis A sig dir hdir c hc u hcompat,
    patch_adapted D basis A sig dir hdir c hc u, ?_, ?_⟩
  · intro n i
    exact (FiniteDirectedVolterraPath.input_ae D basis A sig dir hdir ((Tgrid) c n)
      (f ((Tgrid) c n)) (u n) (hf ((Tgrid) c n)) (hu n) i).trans
      ((patch_clip_ae D basis A sig dir hdir c hc u hcompat n i).symm.fun_comp
        (fun x : ℝ ↦ (sig i * x) • dir i))
  have hsolutions : ∀ᵐ ω ∂P, ∀ n i, (st) (u n) i 0 ω = 1 ∧ ∀ s ≤ (Tgrid) c n,
      (st) (u n) i s ω = 1 + (∫ r in Ioc (0:ℝ) (s:ℝ), ∑ j, A i j * (st) (u n) j r.toNNReal ω) +
        (I) (g n i) s ω :=
    ae_all_iff.mpr (fun n ↦
      (FiniteDirectedVolterraPath.solution D basis A sig dir hdir ((Tgrid) c n)
        (f ((Tgrid) c n)) (u n) (hf ((Tgrid) c n)) (hu n)).2.2.2)
  filter_upwards [all_patch_agrees D basis A sig dir hdir c hc u hcompat, hsolutions]
    with ω hU hsol
  intro n i
  refine ⟨(hU n i 0 bot_le).trans (hsol n i).1, ?_⟩
  intro s hs
  change patch D basis A sig dir hdir c hc u i s ω = _
  rw [hU n i s hs, (hsol n i).2 s hs]
  have hd : (∫ r in Ioc (0:ℝ) (s:ℝ), ∑ j, A i j * (st) (u n) j r.toNNReal ω) =
      ∫ r in Ioc (0:ℝ) (s:ℝ), ∑ j, A i j * U j r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (A i j * ·)
      (hU n j r.toNNReal (((Real.toNNReal_le_iff_le_coe).mpr hr.2).trans hs)).symm
  rw [hd]

end BCCK.FiniteDirectedVolterraGlobal
