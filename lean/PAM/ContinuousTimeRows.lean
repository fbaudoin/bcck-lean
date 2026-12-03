module

public import PAM.OrderedWienerMesh
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Continuous deterministic time functions in closed interval-row spaces

Finite uniform left-endpoint rows approximate a continuous function on a
bounded horizon in the actual vector-valued L² norm. The statement uses no
separability assumption on the value space and retains the null initial slice.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

namespace PAM.ContinuousTimeRows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A continuous deterministic time function has genuine L² membership after
restriction to a bounded horizon. -/
theorem memLp_cutoff (f : ℝ≥0 → E) (hf : Continuous f) (t : ℝ≥0) :
    MemLp ((Ioc 0 t).indicator f) 2 HilbertStepEnergy.timeMeasure := by
  have hfin : HilbertStepEnergy.timeMeasure (Ioc 0 t) ≠ ∞ := by
    rw [HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top
  have := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  apply (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
  exact MemLp.of_bound hf.stronglyMeasurable.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hM s ⟨hs.1.le, hs.2⟩)

/-- The actual bounded-horizon deterministic L² class. -/
def cutoff (f : ℝ≥0 → E) (hf : Continuous f) (t : ℝ≥0) :
    Lp E 2 HilbertStepEnergy.timeMeasure :=
  (memLp_cutoff f hf t).toLp ((Ioc 0 t).indicator f)

omit [NormedSpace ℝ E] in
/-- The class retains the original deterministic representative. -/
theorem cutoff_ae_eq (f : ℝ≥0 → E) (hf : Continuous f) (t : ℝ≥0) :
    cutoff f hf t =ᵐ[HilbertStepEnergy.timeMeasure] (Ioc 0 t).indicator f :=
  (memLp_cutoff f hf t).coeFn_toLp

/-- A positive time in a finite monotone grid belongs to an actual cell. -/
theorem exists_cell (t : ℕ → ℝ≥0) (ht0 : t 0 = 0) (m : ℕ) (s : ℝ≥0)
    (hs : 0 < s) (hst : s ≤ t m) :
    ∃ j : Fin m, s ∈ Ioc (t j) (t (j.val + 1)) := by
  induction m with
  | zero => exact False.elim ((not_lt_of_ge (ht0 ▸ hst)) hs)
  | succ m ih =>
    by_cases hsm : s ≤ t m
    · obtain ⟨j, hj⟩ := ih hsm
      exact ⟨j.castSucc, hj⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, lt_of_not_ge hsm, hst⟩

/-- Monotone grid cells cannot overlap at the half-open endpoints. -/
theorem cell_unique (t : ℕ → ℝ≥0) (ht : Monotone t) {m : ℕ}
    {s : ℝ≥0} {i j : Fin m} (hi : s ∈ Ioc (t i) (t (i.val + 1)))
    (hj : s ∈ Ioc (t j) (t (j.val + 1))) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge (hi.2.trans (ht (Nat.succ_le_of_lt h)))) hj.1)
  · exact h
  · exact False.elim ((not_lt_of_ge (hj.2.trans (ht (Nat.succ_le_of_lt h)))) hi.1)

/-- The literal finite uniform left-endpoint approximation. -/
def step (f : ℝ≥0 → E) (T : ℝ≥0) (m : ℕ) : Lp E 2 HilbertStepEnergy.timeMeasure :=
  ∑ j : Fin m, indicatorConstLp 2
    (measurableSet_Ioc (a := OrderedWienerMesh.grid T m j)
      (b := OrderedWienerMesh.grid T m (j.val + 1)))
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (f (OrderedWienerMesh.grid T m j))

omit [NormedSpace ℝ E] in
/-- The finite row sum retains its actual pointwise time indicators. -/
theorem step_ae_eq (f : ℝ≥0 → E) (T : ℝ≥0) (m : ℕ) :
    step f T m =ᵐ[HilbertStepEnergy.timeMeasure] (fun s ↦
      ∑ j : Fin m, (Ioc (OrderedWienerMesh.grid T m j)
        (OrderedWienerMesh.grid T m (j.val + 1))).indicator
          (fun _ ↦ f (OrderedWienerMesh.grid T m j)) s) := by
  have hr : ∀ᵐ s ∂HilbertStepEnergy.timeMeasure, ∀ j : Fin m,
      indicatorConstLp 2 (measurableSet_Ioc (a := OrderedWienerMesh.grid T m j)
        (b := OrderedWienerMesh.grid T m (j.val + 1)))
        (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
        (f (OrderedWienerMesh.grid T m j)) s =
          (Ioc (OrderedWienerMesh.grid T m j) (OrderedWienerMesh.grid T m (j.val + 1))).indicator
            (fun _ ↦ f (OrderedWienerMesh.grid T m j)) s :=
    ae_all_iff.mpr (fun _ ↦ indicatorConstLp_coeFn)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin m ↦ indicatorConstLp 2
      (measurableSet_Ioc (a := OrderedWienerMesh.grid T m j)
        (b := OrderedWienerMesh.grid T m (j.val + 1)))
      (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      (f (OrderedWienerMesh.grid T m j))), hr] with s hs hr
  exact hs.trans (Finset.sum_congr rfl fun j _ ↦ hr j)

/-- Any closed linear L² space containing the sampled left-endpoint rows of a
continuous function contains its actual bounded-horizon cutoff. -/
theorem cutoff_mem_of_left_rows (f : ℝ≥0 → E) (hf : Continuous f) (T : ℝ≥0)
    (S : Submodule ℝ (Lp E 2 HilbertStepEnergy.timeMeasure))
    (hS : IsClosed (S : Set (Lp E 2 HilbertStepEnergy.timeMeasure)))
    (hrow : ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
      indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
        (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (f a) ∈ S) :
    cutoff f hf T ∈ S := by
  classical
  apply (Metric.mem_of_closed' hS).mpr
  intro ε hε
  let C := HilbertStepEnergy.timeMeasure.real (Ioc 0 T) ^ (1 / (2 : ℝ≥0∞).toReal)
  let η := ε / (C + 1)
  have hC : 0 ≤ C := by positivity
  have hη : 0 < η := by positivity
  have hu := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  obtain ⟨m, hm⟩ := exists_nat_gt ((T : ℝ) / δ)
  have hmpos : 0 < m := by
    exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ (T : ℝ) / δ) hm)
  have hgap : (T : ℝ) / m < δ := by
    apply (div_lt_iff₀ (by exact_mod_cast hmpos : (0 : ℝ) < m)).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hm
  have hstep : step f T m ∈ S := by
    unfold step
    apply S.sum_mem
    intro j _
    apply hrow
    · exact OrderedWienerMesh.monotone_grid T m (Nat.le_succ _)
    · exact (OrderedWienerMesh.monotone_grid T m (Nat.succ_le_of_lt j.isLt)).trans_eq
        (OrderedWienerMesh.grid_last T m hmpos)
  refine ⟨step f T m, hstep, ?_⟩
  let g : Lp ℝ 2 HilbertStepEnergy.timeMeasure := indicatorConstLp 2
    (measurableSet_Ioc (a := 0) (b := T))
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) η
  have hnorm : ‖cutoff f hf T - step f T m‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (cutoff f hf T) (step f T m), cutoff_ae_eq f hf T,
      step_ae_eq f T m,
      (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Ioc (a := 0) (b := T))
        (hμs := by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (c := η))]
      with s hd hc hs hg
    rw [hd]
    simp only [Pi.sub_apply]
    rw [hc, hs]
    dsimp only [g]
    rw [hg]
    by_cases hst : s ∈ Ioc 0 T
    · obtain ⟨j, hj⟩ := exists_cell (OrderedWienerMesh.grid T m)
        (OrderedWienerMesh.grid_zero T m) m s hst.1
        (by simpa only [OrderedWienerMesh.grid_last T m hmpos] using hst.2)
      rw [Finset.sum_eq_single j]
      · rw [indicator_of_mem hst, indicator_of_mem hj, indicator_of_mem hst,
          Real.norm_eq_abs, abs_of_pos hη]
        apply le_of_lt
        rw [← dist_eq_norm]
        have hjT : OrderedWienerMesh.grid T m j ≤ T :=
          (OrderedWienerMesh.monotone_grid T m j.isLt.le).trans_eq
            (OrderedWienerMesh.grid_last T m hmpos)
        apply hδf s ⟨hst.1.le, hst.2⟩ (OrderedWienerMesh.grid T m j) ⟨bot_le, hjT⟩
        change |(s : ℝ) - OrderedWienerMesh.grid T m j| < δ
        rw [abs_of_nonneg (sub_nonneg.mpr (show (OrderedWienerMesh.grid T m j : ℝ) ≤ s from hj.1.le))]
        apply lt_of_le_of_lt _ hgap
        rw [← OrderedWienerMesh.grid_gap T m j.val]
        exact sub_le_sub_right (show (s : ℝ) ≤ OrderedWienerMesh.grid T m (j.val + 1) from hj.2) _
      · intro k _ hkj
        apply indicator_of_notMem
        intro hk
        exact hkj (cell_unique (OrderedWienerMesh.grid T m)
          (OrderedWienerMesh.monotone_grid T m) hk hj)
      · exact fun hjn ↦ False.elim (hjn (Finset.mem_univ j))
    · have hz : (∑ j : Fin m, (Ioc (OrderedWienerMesh.grid T m j)
          (OrderedWienerMesh.grid T m (j.val + 1))).indicator
            (fun _ ↦ f (OrderedWienerMesh.grid T m j)) s) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        apply indicator_of_notMem
        intro hj
        apply hst
        exact ⟨lt_of_le_of_lt bot_le hj.1, hj.2.trans (by
          exact (OrderedWienerMesh.monotone_grid T m (Nat.succ_le_of_lt j.isLt)).trans_eq
            (OrderedWienerMesh.grid_last T m hmpos))⟩
      rw [indicator_of_notMem hst, hz, indicator_of_notMem hst]
      simp
  rw [dist_eq_norm]
  apply lt_of_le_of_lt hnorm
  change ‖indicatorConstLp 2 _ _ η‖ < ε
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_eq_abs, abs_of_pos hη]
  change η * C < ε
  calc
    _ < η * (C + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
    _ = ε := div_mul_cancel₀ ε (by positivity)

end PAM.ContinuousTimeRows
