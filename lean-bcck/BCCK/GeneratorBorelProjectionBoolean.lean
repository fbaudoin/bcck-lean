module

public import BCCK.GeneratorBorelProjection

/-! # Boolean and countable laws for the original Borel projections -/

@[expose] public section
open MeasureTheory Filter Set Function
open scoped ENNReal Topology InnerProductSpace symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace BCCK.GeneratorBorelProjection
open HeatResolventRangeCalculus

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
local notation "H" => Lp ℂ 2 μ
local notation "ν" => ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK
local notation "J" => ResolventCyclicCalculus.action μ p hp hn hmass hsym r C hu hc hCK

local notation "E" => coordinateOperator μ p hp hn hmass hsym r C hu hc hCK
local notation "F" => coordinateApply μ p hp hn hmass hsym r C hu hc hCK

private theorem coordinate_congr {A B : Set Coordinate}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : A = B) :
    E A hA = E B hB := by
  subst B
  rfl

theorem coordinate_empty : E ∅ MeasurableSet.empty = 0 := by
  ext u : 1
  change E ∅ MeasurableSet.empty u = 0
  apply norm_eq_zero.mp
  have h := coordinateApply_norm_sq μ p hp hn hmass hsym r C hu hc hCK ∅ MeasurableSet.empty u
  rw [Measure.real, measure_empty, ENNReal.toReal_zero] at h
  change ‖F ∅ MeasurableSet.empty u‖ = 0
  by_contra hne
  exact (sq_pos_of_ne_zero hne).ne' h

theorem coordinate_disjoint_union {A B : Set Coordinate}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    E (A ∪ B) (hA.union hB) = E A hA + E B hB := by
  ext u : 1
  change J u (indicatorClass (ν u) (A ∪ B) (hA.union hB)) =
    J u (indicatorClass (ν u) A hA) + J u (indicatorClass (ν u) B hB)
  unfold indicatorClass
  rw [indicatorConstLp_disjoint_union hA hB (measure_ne_top (ν u) A)
    (measure_ne_top (ν u) B) hd 1, map_add]

theorem coordinate_comp_eq_zero_of_disjoint {A B : Set Coordinate}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    (E A hA).comp (E B hB) = 0 := by
  ext u : 1
  let v := E B hB u
  change E A hA v = 0
  have hv : E B hB v = v := congrArg (fun Q : H →L[ℂ] H ↦ Q u)
    (coordinateOperator_idempotent μ p hp hn hmass hsym r C hu hc hCK B hB)
  have hbound : ‖E A hA v + v‖ ≤ ‖v‖ := by
    have hb := coordinateApply_norm_le μ p hp hn hmass hsym r C hu hc hCK (A ∪ B) (hA.union hB) v
    change ‖E (A ∪ B) (hA.union hB) v‖ ≤ ‖v‖ at hb
    rw [coordinate_disjoint_union μ p hp hn hmass hsym r C hu hc hCK hA hB hd] at hb
    change ‖E A hA v + E B hB v‖ ≤ ‖v‖ at hb
    rwa [hv] at hb
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hbound
  rw [norm_add_sq (𝕜 := ℂ)] at hsq
  have he : RCLike.re (inner ℂ (E A hA v) v) = ‖E A hA v‖ ^ 2 := by
    change (inner ℂ (E A hA v) v).re = _
    rw [coordinateOperator_re_inner,
      coordinateOperator_apply, coordinateApply_norm_sq]
  rw [he] at hsq
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖E A hA v‖]

theorem coordinate_comp {A B : Set Coordinate}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (E A hA).comp (E B hB) = E (A ∩ B) (hA.inter hB) := by
  let I := A ∩ B
  let D := A \ B
  let V := B \ A
  have hC : MeasurableSet I := hA.inter hB
  have hD : MeasurableSet D := hA.diff hB
  have hV : MeasurableSet V := hB.diff hA
  have hA' : A = I ∪ D := by dsimp [I, D]; ext x; simp
  have hB' : B = I ∪ V := by dsimp [I, V]; ext x; simp; tauto
  have hCD : Disjoint I D := by
    exact Set.disjoint_left.mpr (fun _ hx hy ↦ hy.2 hx.2)
  have hCV : Disjoint I V := by
    exact Set.disjoint_left.mpr (fun _ hx hy ↦ hy.2 hx.1)
  have hDC : Disjoint D I := hCD.symm
  have hDV : Disjoint D V := by
    exact Set.disjoint_left.mpr (fun _ hx hy ↦ hx.2 hy.1)
  have eA : E A hA = E I hC + E D hD := by
    exact (coordinate_congr μ p hp hn hmass hsym r C hu hc hCK hA (hC.union hD) hA').trans
      (coordinate_disjoint_union μ p hp hn hmass hsym r C hu hc hCK hC hD hCD)
  have eB : E B hB = E I hC + E V hV := by
    exact (coordinate_congr μ p hp hn hmass hsym r C hu hc hCK hB (hC.union hV) hB').trans
      (coordinate_disjoint_union μ p hp hn hmass hsym r C hu hc hCK hC hV hCV)
  rw [eA, eB, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add,
    coordinateOperator_idempotent,
    coordinate_comp_eq_zero_of_disjoint μ p hp hn hmass hsym r C hu hc hCK hC hV hCV,
    coordinate_comp_eq_zero_of_disjoint μ p hp hn hmass hsym r C hu hc hCK hD hC hDC,
    coordinate_comp_eq_zero_of_disjoint μ p hp hn hmass hsym r C hu hc hCK hD hV hDV]
  simp [I]

private def finiteUnion (A : ℕ → Set Coordinate) (S : Finset ℕ) : Set Coordinate :=
  ⋃ i ∈ S, A i

private theorem finiteUnion_measurable (A : ℕ → Set Coordinate)
    (hA : ∀ i, MeasurableSet (A i)) (S : Finset ℕ) :
    MeasurableSet (finiteUnion A S) :=
  S.measurableSet_biUnion (fun i _ ↦ hA i)

private theorem coordinate_finset (A : ℕ → Set Coordinate) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (S : Finset ℕ) :
    E (finiteUnion A S) (finiteUnion_measurable A hA S) =
      ∑ i ∈ S, E (A i) (hA i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have he : finiteUnion A ∅ = ∅ := by simp [finiteUnion]
    exact (coordinate_congr μ p hp hn hmass hsym r C hu hc hCK
      (finiteUnion_measurable A hA ∅) MeasurableSet.empty he).trans
      (coordinate_empty μ p hp hn hmass hsym r C hu hc hCK)
  | @insert i S hi hS =>
    have he : finiteUnion A (insert i S) = A i ∪ finiteUnion A S := by
      ext x
      simp [finiteUnion]
    have hd' : Disjoint (A i) (finiteUnion A S) := by
      rw [Set.disjoint_left]
      intro x hx hxS
      obtain ⟨j, hj, hxj⟩ : ∃ j ∈ S, x ∈ A j := by simpa [finiteUnion] using hxS
      exact Set.disjoint_left.mp (hd (show i ≠ j from fun h ↦ hi (h ▸ hj))) hx hxj
    have h := coordinate_disjoint_union μ p hp hn hmass hsym r C hu hc hCK
      (hA i) (finiteUnion_measurable A hA S) hd'
    rw [Finset.sum_insert hi, ← hS, ← h]
    exact coordinate_congr μ p hp hn hmass hsym r C hu hc hCK _ _ he

/-- The actual original strong sum over disjoint measurable coordinate sets. -/
theorem coordinate_tendsto_sum (A : ℕ → Set Coordinate) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (u : H) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, E (A i) (hA i) u)
      atTop (𝓝 (E (⋃ i, A i) (MeasurableSet.iUnion hA) u)) := by
  let U := ⋃ i, A i
  let T := fun n : ℕ ↦ finiteUnion A (Finset.range n)
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  have hT (n : ℕ) : MeasurableSet (T n) := finiteUnion_measurable A hA _
  have hsub (n : ℕ) : T n ⊆ U := by
    intro x hx
    obtain ⟨i, _, hi⟩ : ∃ i < n, x ∈ A i := by simpa [T, finiteUnion] using hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hmono : Monotone T := by
    intro n m hnm x hx
    obtain ⟨i, hin, hi⟩ : ∃ i < n, x ∈ A i := by simpa [T, finiteUnion] using hx
    have hm : ∃ i < m, x ∈ A i := ⟨i, hin.trans_le hnm, hi⟩
    simpa [T, finiteUnion] using hm
  have hinter : (⋂ n, U \ T n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hall := Set.mem_iInter.mp hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hall 0).1
    have hmem : x ∈ T (i+1) := by
      have he : ∃ j < i + 1, x ∈ A j := ⟨i, Nat.lt_succ_self i, hi⟩
      simpa [T, finiteUnion] using he
    exact (hall (i+1)).2 hmem
  have hdec : Antitone (fun n ↦ U \ T n) :=
    fun n m hnm ↦ sdiff_subset_sdiff_right (hmono hnm)
  have hm := tendsto_measure_iInter_atTop (μ := ν u)
    (fun n ↦ (hU.diff (hT n)).nullMeasurableSet) hdec ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hm
  have hsymm : Tendsto (fun n ↦ ν u (T n ∆ U)) atTop (𝓝 0) := by
    simpa only [symmDiff_of_le (hsub _), Function.comp_def] using hm
  have hLp : Tendsto (fun n ↦ indicatorClass (ν u) (T n) (hT n)) atTop
      (𝓝 (indicatorClass (ν u) U hU)) := by
    unfold indicatorClass
    exact tendsto_indicatorConstLp_set (by norm_num) hsymm
  have hcomp := (J u).continuous.continuousAt.tendsto.comp hLp
  change Tendsto (fun n ↦ E (T n) (hT n) u) atTop
    (𝓝 (E U hU u)) at hcomp
  convert hcomp using 1
  funext n
  rw [coordinate_finset μ p hp hn hmass hsym r C hu hc hCK A hA hd]
  simp only [sum_apply]

theorem coordinate_univ : E Set.univ MeasurableSet.univ = 1 := by
  ext u : 1
  change J u (indicatorClass (ν u) Set.univ MeasurableSet.univ) = u
  have he : indicatorClass (ν u) Set.univ MeasurableSet.univ =
      ContinuousMap.toLp 2 (ν u) ℝ (1 : C(Coordinate, ℝ)) := by
    apply Lp.ext
    unfold indicatorClass
    filter_upwards [indicatorConstLp_coeFn (μ := ν u) (p := 2)
      (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _) (c := (1:ℝ)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u) (1 : C(Coordinate, ℝ))] with x hx hy
    rw [hx, hy, Set.indicator_univ, ContinuousMap.one_apply]
  rw [he, ResolventCyclicCalculus.action_toLp]
  change (calculusHom μ p hp hn hmass hsym r C hu hc hCK 1) u = u
  rw [map_one]
  rfl

local notation "G" => operator μ p hp hn hmass hsym r C hu hc hCK

/-- The common generator projection-valued resolution is normalized on the whole line. -/
theorem operator_univ : G Set.univ MeasurableSet.univ = 1 := by
  simpa only [operator, Set.preimage_univ] using
    coordinate_univ μ p hp hn hmass hsym r C hu hc hCK

theorem operator_empty : G ∅ MeasurableSet.empty = 0 := by
  simpa only [operator, Set.preimage_empty] using
    coordinate_empty μ p hp hn hmass hsym r C hu hc hCK

theorem operator_isSelfAdjoint (A : Set ℝ) (hA : MeasurableSet A) :
    IsSelfAdjoint (G A hA) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (coordinateOperator_symmetric μ p hp hn hmass hsym r C hu hc hCK
      _ (GeneratorScalarMeasure.measurable_parameter hA))

/-- Products of generator spectral projections represent intersections. -/
theorem operator_comp {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (G A hA).comp (G B hB) = G (A ∩ B) (hA.inter hB) := by
  simpa only [operator, Set.preimage_inter] using
    coordinate_comp μ p hp hn hmass hsym r C hu hc hCK
      (GeneratorScalarMeasure.measurable_parameter hA)
      (GeneratorScalarMeasure.measurable_parameter hB)

/-- Countable additivity is strong on each original complex spatial vector. -/
theorem operator_tendsto_sum (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (u : H) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, G (A i) (hA i) u)
      atTop (𝓝 (G (⋃ i, A i) (MeasurableSet.iUnion hA) u)) := by
  let B := fun n ↦ GeneratorScalarMeasure.parameter ⁻¹' A n
  have hB (n : ℕ) : MeasurableSet (B n) := GeneratorScalarMeasure.measurable_parameter (hA n)
  have hBd : Pairwise (Disjoint on B) :=
    fun _ _ hij ↦ (hd hij).preimage GeneratorScalarMeasure.parameter
  simpa only [operator, Set.preimage_iUnion, B] using
    coordinate_tendsto_sum μ p hp hn hmass hsym r C hu hc hCK B hB hBd u

end BCCK.GeneratorBorelProjection
