module
public import BCCK.DyadicPathPast
public import BCCK.StoppingTimeUpwardGrid

/-! # Exact Markov tests at every finite stopping time on continuous paths -/

@[expose] public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicPathStopping
open DyadicGridLaw DyadicPathPast

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]


/-- The state at an everywhere-finite stopping time is measurable in its exact stopped past. -/
theorem measurable_stopped (τ : C(ℝ≥0,X) → ℝ≥0)
    (hτ : IsStoppingTime (natural (X := X)) (fun a ↦ (τ a : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun a ↦ a (τ a)) := by
  have ha : StronglyAdapted (natural (X := X)) (fun t (a : C(ℝ≥0,X)) ↦ a t) :=
    Filtration.stronglyAdapted_natural
      (u := fun t (a : C(ℝ≥0,X)) ↦ a t) (fun t ↦ (ContinuousMap.measurable_eval t).stronglyMeasurable)
  have hp := ha.isStronglyProgressive_of_continuous (fun a ↦ a.continuous)
  have hm := measurable_stoppedValue hp hτ
  have he : stoppedValue (fun t (a : C(ℝ≥0,X)) ↦ a t)
      (fun a ↦ (τ a : WithTop ℝ≥0)) = (fun a ↦ a (τ a)) := by
    funext a
    change a ((τ a : WithTop ℝ≥0).untopA) = a (τ a)
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rwa [he] at hm

omit [SecondCountableTopology X] in
/-- Evaluation at a finite measurable random time is measurable. -/
theorem measurable_at (τ : C(ℝ≥0,X) → ℝ≥0) (hτ : Measurable τ) :
    Measurable (fun a : C(ℝ≥0,X) ↦ a (τ a)) := by
  have he : Measurable (Function.uncurry (fun t (a : C(ℝ≥0,X)) ↦ a t)) :=
    measurable_uncurry_of_continuous_of_measurable (fun a ↦ a.continuous)
      (fun t ↦ ContinuousMap.measurable_eval t)
  exact he.comp (hτ.prodMk measurable_id)

theorem measurable_time (τ : C(ℝ≥0,X) → ℝ≥0)
    (hτ : IsStoppingTime (natural (X := X)) (fun a ↦ (τ a : WithTop ℝ≥0))) : Measurable τ := by
  have h : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD (0 : ℝ≥0)
  exact h.mono hτ.measurableSpace_le le_rfl

variable (P : Measure C(ℝ≥0,X)) [IsProbabilityMeasure P]
    (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X)
    (hgrid : ∀ n, P.map (fun a : C(ℝ≥0,X) ↦ fun k ↦ a (clock n k)) = gridLaw T x n)

include hzero hcomp hgrid in
/-- Each countably valued finite stopping time satisfies the exact event identity. -/
theorem setLIntegral_countablyValued (τ : C(ℝ≥0,X) → ℝ≥0)
    (hτ : IsStoppingTime (natural (X := X)) (fun a ↦ (τ a : WithTop ℝ≥0)))
    (hcount : (range (fun a ↦ (τ a : WithTop ℝ≥0))).Countable)
    {u : ℝ≥0} (hu : 0 < u) {g : X → ℝ≥0∞} (hg : Continuous g)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hgb : ∀ y, g y ≤ B)
    (htrans : ContinuousOn (fun v : ℝ≥0 × X ↦ ∫⁻ y, g y ∂T v.1 v.2) {v | 0 < v.1})
    {A : Set C(ℝ≥0,X)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫⁻ a in A, g (a (τ a+u)) ∂P) =
      ∫⁻ a in A, (∫⁻ y, g y ∂T u (a (τ a))) ∂P := by
  let R := range (fun a ↦ (τ a : WithTop ℝ≥0))
  let D (q : R) : Set C(ℝ≥0,X) := A ∩ {a | (τ a : WithTop ℝ≥0) = q.val}
  let s (q : R) : ℝ≥0 := q.val.untopD 0
  have hs (q : R) : (s q : WithTop ℝ≥0) = q.val := by
    obtain ⟨a,ha⟩ := q.property
    change (τ a : WithTop ℝ≥0) = q.val at ha
    change ((q.val.untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) = q.val
    rw [← ha, WithTop.untopD_coe]
  have hsA (q : R) : MeasurableSet[(natural (X := X)) (s q)] (D q) := by
    have he := hτ.measurableSet_eq_of_countable_range hcount (s q)
    have h := (hA.2 (s q)).inter he
    have heq : (A ∩ {a | (τ a : WithTop ℝ≥0) ≤ s q}) ∩
        {a | (τ a : WithTop ℝ≥0) = s q} = D q := by
      ext a
      simp only [mem_inter_iff, mem_ofPred_eq, D, hs]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
    exact heq ▸ h
  have hD (q : R) : MeasurableSet (D q) := ((natural (X := X))).le _ _ (hsA q)
  have hpair : Pairwise (Disjoint on D) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro a hi hj
    exact hij (Subtype.ext (hi.2.symm.trans hj.2))
  have hUnion : (⋃ q : R, D q) = A := by
    ext a
    simp only [mem_iUnion, D, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.choose_spec.1, fun h ↦ ⟨⟨τ a,mem_range_self a⟩,h,rfl⟩⟩
  have hcountR : Countable R := hcount.to_subtype
  rw [← hUnion, lintegral_iUnion hD hpair, lintegral_iUnion hD hpair]
  apply tsum_congr
  intro q
  have ht (a : C(ℝ≥0,X)) (ha : a ∈ D q) : τ a = s q :=
    WithTop.coe_injective (ha.2.trans (hs q).symm)
  calc
    _ = ∫⁻ a in D q, g (a (s q+u)) ∂P :=
      setLIntegral_congr_fun (hD q) (fun a ha ↦ by rw [ht a ha])
    _ = ∫⁻ a in D q, (∫⁻ y, g y ∂T u (a (s q))) ∂P :=
      setLIntegral P T hzero hcomp x hgrid hu hg hB hgb htrans (hsA q)
    _ = _ := setLIntegral_congr_fun (hD q) (fun a ha ↦ by rw [ht a ha])

include hzero hcomp hgrid in
/-- The original transition gives the stopped-event identity at every
everywhere-finite stopping time, without a bound or range restriction on the time. -/
theorem setLIntegral_stopping (τ : C(ℝ≥0,X) → ℝ≥0)
    (hτ : IsStoppingTime (natural (X := X)) (fun a ↦ (τ a : WithTop ℝ≥0)))
    {u : ℝ≥0} (hu : 0 < u) {g : X → ℝ≥0∞} (hg : Continuous g)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hgb : ∀ y, g y ≤ B)
    (htrans : ContinuousOn (fun v : ℝ≥0 × X ↦ ∫⁻ y, g y ∂T v.1 v.2) {v | 0 < v.1})
    {A : Set C(ℝ≥0,X)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫⁻ a in A, g (a (τ a+u)) ∂P) =
      ∫⁻ a in A, (∫⁻ y, g y ∂T u (a (τ a))) ∂P := by
  let δ (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδl : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let σ (n : ℕ) (a : C(ℝ≥0,X)) := StoppingTimeUpwardGrid.round (δ n) (τ a)
  have hσ (n : ℕ) : IsStoppingTime (natural (X := X)) (fun a ↦ (σ n a : WithTop ℝ≥0)) :=
    StoppingTimeUpwardGrid.isStoppingTime (natural (X := X)) τ hτ (δ n) (hδ n)
  have haσ (n : ℕ) : MeasurableSet[(hσ n).measurableSpace] A :=
    hτ.measurableSpace_mono (hσ n)
      (fun a ↦ WithTop.coe_le_coe.mpr (StoppingTimeUpwardGrid.le_round _ _ (hδ n))) A hA
  let H (z : X) := ∫⁻ y, g y ∂T u z
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have h := (htrans (u,z) hu).continuousAt ((isOpen_lt continuous_const continuous_fst).mem_nhds hu)
    exact h.comp (continuous_const.prodMk continuous_id).continuousAt
  have hHb (z : X) : H z ≤ B := (lintegral_mono hgb).trans_eq (by simp)
  let F (n : ℕ) (a : C(ℝ≥0,X)) := g (a (σ n a+u))
  let G (n : ℕ) (a : C(ℝ≥0,X)) := H (a (σ n a))
  have hF n : Measurable (F n) := hg.measurable.comp
    (measurable_at _ ((measurable_time _ (hσ n)).add measurable_const))
  have hG n : Measurable (G n) := hH.measurable.comp (measurable_at _ (measurable_time _ (hσ n)))
  have hlim (a : C(ℝ≥0,X)) : Tendsto (fun n ↦ σ n a) atTop (𝓝 (τ a)) :=
    StoppingTimeUpwardGrid.tendsto_round δ hδ hδl (τ a)
  have hBd : ∫⁻ _ : C(ℝ≥0,X), B ∂P.restrict A ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hB (measure_lt_top _ _).ne
  have hf := tendsto_lintegral_of_dominated_convergence (μ := P.restrict A) (fun _ ↦ B)
    hF (fun n ↦ Eventually.of_forall (fun a ↦ hgb (a (σ n a+u)))) hBd
    (Eventually.of_forall (fun a ↦ hg.continuousAt.tendsto.comp
      (a.continuous.continuousAt.tendsto.comp ((hlim a).add_const u))))
  have hg' := tendsto_lintegral_of_dominated_convergence (μ := P.restrict A) (fun _ ↦ B)
    hG (fun n ↦ Eventually.of_forall (fun a ↦ hHb (a (σ n a)))) hBd
    (Eventually.of_forall (fun a ↦ hH.continuousAt.tendsto.comp
      (a.continuous.continuousAt.tendsto.comp (hlim a))))
  refine tendsto_nhds_unique hf (hg'.congr' (Eventually.of_forall fun n ↦ ?_))
  exact (setLIntegral_countablyValued P T hzero hcomp x hgrid (σ n) (hσ n)
    (StoppingTimeUpwardGrid.countable_range (δ n) τ) hu hg hB hgb htrans (haσ n)).symm

end BCCK.DyadicPathStopping
