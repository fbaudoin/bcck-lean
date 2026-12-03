module

public import BCCK.ResolventCyclicCalculus
public import BCCK.GeneratorScalarMeasure

/-! # Common Borel projections of the original resolvent calculus -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace BCCK.GeneratorBorelProjection
open HeatResolventRangeCalculus

def indicatorClass (ν : Measure Coordinate) [IsFiniteMeasure ν]
    (B : Set Coordinate) (hB : MeasurableSet B) : Lp ℝ 2 ν :=
  indicatorConstLp 2 hB (measure_ne_top ν B) 1

private theorem indicatorClass_ae (ν : Measure Coordinate) [IsFiniteMeasure ν]
    (B : Set Coordinate) (hB : MeasurableSet B) :
    (indicatorClass ν B hB : Coordinate → ℝ) =ᵐ[ν] B.indicator (fun _ ↦ 1) :=
  indicatorConstLp_coeFn

private def pullback (ν ξ : Measure Coordinate) (h : ν ≤ ξ) : Lp ℝ 2 ξ →L[ℝ] Lp ℝ 2 ν :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using h)

private theorem pullback_ae (ν ξ : Measure Coordinate) (h : ν ≤ ξ) (v : Lp ℝ 2 ξ) :
    (pullback ν ξ h v : Coordinate → ℝ) =ᵐ[ν] v :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

private theorem pullback_indicator (ν ξ : Measure Coordinate)
    [IsFiniteMeasure ν] [IsFiniteMeasure ξ] (h : ν ≤ ξ)
    (B : Set Coordinate) (hB : MeasurableSet B) :
    pullback ν ξ h (indicatorClass ξ B hB) = indicatorClass ν B hB := by
  apply Lp.ext
  exact (pullback_ae ν ξ h _).trans
    (((h.absolutelyContinuous).ae_eq (indicatorClass_ae ξ B hB)).trans
      (indicatorClass_ae ν B hB).symm)

private theorem pullback_toLp (ν ξ : Measure Coordinate)
    [IsFiniteMeasure ν] [IsFiniteMeasure ξ] (h : ν ≤ ξ) (f : C(Coordinate, ℝ)) :
    pullback ν ξ h (ContinuousMap.toLp 2 ξ ℝ f) = ContinuousMap.toLp 2 ν ℝ f := by
  apply Lp.ext
  exact (pullback_ae ν ξ h _).trans
    (((h.absolutelyContinuous).ae_eq (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ξ f)).trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν f).symm)

private theorem exists_approx (ξ : Measure Coordinate) [IsFiniteMeasure ξ]
    (B : Set Coordinate) (hB : MeasurableSet B) :
    ∃ a : ℕ → C(Coordinate, ℝ), ∀ (ν : Measure Coordinate) [IsFiniteMeasure ν], ν ≤ ξ →
      Tendsto (fun n ↦ ContinuousMap.toLp 2 ν ℝ (a n)) atTop (𝓝 (indicatorClass ν B hB)) := by
  have hd := ContinuousMap.toLp_denseRange (p := 2) ℝ ξ ℝ (by norm_num)
  obtain ⟨f, hmem, hf⟩ := mem_closure_iff_seq_limit.mp (hd (indicatorClass ξ B hB))
  choose a ha using hmem
  have ht : Tendsto (fun n ↦ ContinuousMap.toLp 2 ξ ℝ (a n)) atTop
      (𝓝 (indicatorClass ξ B hB)) := by
    simpa only [ha] using hf
  refine ⟨a, fun ν _ h ↦ ?_⟩
  simpa only [Function.comp_def, pullback_toLp, pullback_indicator] using
    (pullback ν ξ h).continuous.continuousAt.tendsto.comp ht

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
local notation "L" => calculus μ p hp hn hmass hsym r C hu hc hCK
local notation "J" => ResolventCyclicCalculus.action μ p hp hn hmass hsym r C hu hc hCK

/-- Apply a Borel coordinate indicator in the actual cyclic subspace of the input vector. -/
def coordinateApply (B : Set Coordinate) (hB : MeasurableSet B) (u : H) : H :=
  J u (indicatorClass (ν u) B hB)

local notation "F" => coordinateApply μ p hp hn hmass hsym r C hu hc hCK

/-- The same continuous approximants work for all vectors whose scalar measures
are dominated by a chosen finite measure. -/
private theorem exists_common_approx (ξ : Measure Coordinate) [IsFiniteMeasure ξ]
    (B : Set Coordinate) (hB : MeasurableSet B) :
    ∃ a : ℕ → C(Coordinate, ℝ), ∀ (u : H), ν u ≤ ξ →
      Tendsto (fun n ↦ L (a n) u) atTop (𝓝 (F B hB u)) := by
  obtain ⟨a, ha⟩ := exists_approx ξ B hB
  refine ⟨a, fun u hu' ↦ ?_⟩
  unfold coordinateApply
  exact ResolventCyclicCalculus.tendsto_action μ p hp hn hmass hsym r C hu hc hCK u a
    (indicatorClass (ν u) B hB) (@ha (ν u) inferInstance hu')

theorem coordinateApply_add (B : Set Coordinate) (hB : MeasurableSet B) (u v : H) :
    F B hB (u + v) = F B hB u + F B hB v := by
  obtain ⟨a, ha⟩ := exists_common_approx μ p hp hn hmass hsym r C hu hc hCK
    ((ν u + ν v) + ν (u + v)) B hB
  have hu' : ν u ≤ ν u + ν v + ν (u + v) :=
    (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  have hv' : ν v ≤ ν u + ν v + ν (u + v) :=
    (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have huv' : ν (u + v) ≤ ν u + ν v + ν (u + v) := Measure.le_add_left le_rfl
  apply tendsto_nhds_unique (ha (u + v) huv')
  simpa only [map_add] using (ha u hu').add (ha v hv')

theorem coordinateApply_smul (B : Set Coordinate) (hB : MeasurableSet B) (c : ℂ) (u : H) :
    F B hB (c • u) = c • F B hB u := by
  obtain ⟨a, ha⟩ := exists_common_approx μ p hp hn hmass hsym r C hu hc hCK
    (ν u + ν (c • u)) B hB
  have hu' : ν u ≤ ν u + ν (c • u) := Measure.le_add_right le_rfl
  have hcu' : ν (c • u) ≤ ν u + ν (c • u) := Measure.le_add_left le_rfl
  apply tendsto_nhds_unique (ha (c • u) hcu')
  simpa only [map_smul] using (ha u hu').const_smul c

/-- The squared norm of one coordinate projection is the actual scalar mass. -/
theorem coordinateApply_norm_sq (B : Set Coordinate) (hB : MeasurableSet B) (u : H) :
    ‖F B hB u‖ ^ 2 = (ν u).real B := by
  rw [coordinateApply, LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq,
    PAM.L2Pairing.inner_eq_integral_mul, ← integral_indicator_one hB]
  apply integral_congr_ae
  filter_upwards [indicatorClass_ae (ν u) B hB] with x hx
  simp only [hx]
  by_cases hb : x ∈ B <;> simp [hb]

theorem coordinateApply_norm_le (B : Set Coordinate) (hB : MeasurableSet B) (u : H) :
    ‖F B hB u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coordinateApply_norm_sq, Measure.real]
  have h := ENNReal.toReal_mono (measure_ne_top (ν u) Set.univ)
    (measure_mono (subset_univ B))
  rw [ResolventSpectralMeasure.measure_univ μ p hp hn hmass hsym r C hu hc hCK u,
    ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact h

/-- Common bounded complex-linear operator belonging to a measurable coordinate set. -/
def coordinateOperator (B : Set Coordinate) (hB : MeasurableSet B) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ⟨⟨F B hB, coordinateApply_add μ p hp hn hmass hsym r C hu hc hCK B hB⟩,
      coordinateApply_smul μ p hp hn hmass hsym r C hu hc hCK B hB⟩ 1
    (fun u ↦ by
      change ‖F B hB u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      exact coordinateApply_norm_le μ p hp hn hmass hsym r C hu hc hCK B hB u)

local notation "E" => coordinateOperator μ p hp hn hmass hsym r C hu hc hCK

theorem coordinateOperator_apply (B : Set Coordinate) (hB : MeasurableSet B) (u : H) :
    E B hB u = F B hB u := rfl

/-- The common operator on original vectors for an arbitrary Borel generator set. -/
def operator (B : Set ℝ) (hB : MeasurableSet B) : H →L[ℂ] H :=
  E (GeneratorScalarMeasure.parameter ⁻¹' B)
    (GeneratorScalarMeasure.measurable_parameter hB)

theorem operator_norm_sq (B : Set ℝ) (hB : MeasurableSet B) (u : H) :
    ‖operator μ p hp hn hmass hsym r C hu hc hCK B hB u‖ ^ 2 =
      (GeneratorScalarMeasure.measure μ p hp hn hmass hsym r C hu hc hCK u).real B := by
  rw [operator, coordinateOperator_apply, coordinateApply_norm_sq, Measure.real,
    Measure.real, GeneratorScalarMeasure.measure,
    Measure.map_apply GeneratorScalarMeasure.measurable_parameter hB]

/-- The common generator operator at the zero-frequency singleton vanishes. -/
theorem zero_atom (hr : 0 < r) :
    operator μ p hp hn hmass hsym r C hu hc hCK {0} (measurableSet_singleton 0) = 0 := by
  ext u : 1
  change _ = 0
  apply norm_eq_zero.mp
  have hs := operator_norm_sq μ p hp hn hmass hsym r C hu hc hCK {0}
    (measurableSet_singleton 0) u
  rw [Measure.real, GeneratorScalarMeasure.measure_zero μ p hp hn hmass hsym r C hu hc hCK hr,
    ENNReal.toReal_zero] at hs
  by_contra hne
  exact (sq_pos_of_ne_zero hne).ne' hs

/-- The actual original heat converges strongly to its zero-frequency operator. -/
theorem heat_tendsto_zero_atom (hr : 0 < r) (u : H) :
    Tendsto (fun t : ℝ ↦ HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u)
      atTop (𝓝 (operator μ p hp hn hmass hsym r C hu hc hCK {0}
        (measurableSet_singleton 0) u)) := by
  rw [zero_atom μ p hp hn hmass hsym r C hu hc hCK hr, zero_apply]
  exact ResolventOneAtom.evolution_tendsto_zero μ p hp hn hmass hsym r C hu hCK hr u

theorem coordinateOperator_symmetric (B : Set Coordinate) (hB : MeasurableSet B) :
    (E B hB).toLinearMap.IsSymmetric := by
  intro u v
  obtain ⟨a, ha⟩ := exists_common_approx μ p hp hn hmass hsym r C hu hc hCK (ν u + ν v) B hB
  have hu' := ha u (Measure.le_add_right le_rfl)
  have hv' := ha v (Measure.le_add_left le_rfl)
  have hs (n : ℕ) : inner ℂ (L (a n) u) v = inner ℂ u (L (a n) v) := by
    have hstar : IsSelfAdjoint (L (a n)) := by
      change IsSelfAdjoint ((calculusHom μ p hp hn hmass hsym r C hu hc hCK) (a n))
      exact (IsSelfAdjoint.all (a n)).map (calculusHom μ p hp hn hmass hsym r C hu hc hCK)
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hstar) u v
  have hl := hu'.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  have hr := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) hv'
  change inner ℂ (F B hB u) v = inner ℂ u (F B hB v)
  apply tendsto_nhds_unique hl
  simpa only [hs] using hr

/-- The original cyclic action takes the constant one class to its cyclic vector. -/
private theorem action_one (u : H) :
    J u (ContinuousMap.toLp 2 (ν u) ℝ 1) = u := by
  rw [ResolventCyclicCalculus.action_toLp]
  have he : L 1 = 1 :=
    map_one (calculusHom μ p hp hn hmass hsym r C hu hc hCK)
  rw [he]
  rfl

/-- The coordinate operator has the scalar mass as its actual diagonal form. -/
theorem coordinateOperator_re_inner (B : Set Coordinate) (hB : MeasurableSet B) (u : H) :
    (inner ℂ (E B hB u) u).re = (ν u).real B := by
  let a := indicatorClass (ν u) B hB
  let b := ContinuousMap.toLp 2 (ν u) ℝ (1 : C(Coordinate, ℝ))
  have ha : J u a = E B hB u := rfl
  have hb : J u b = u := action_one μ p hp hn hmass hsym r C hu hc hCK u
  have hsum : ‖E B hB u + u‖ ^ 2 = ‖a + b‖ ^ 2 := by
    rw [← (J u).norm_map (a + b), map_add, ha, hb]
  have hna : ‖E B hB u‖ = ‖a‖ := ha ▸ (J u).norm_map a
  have hnb : ‖u‖ = ‖b‖ := (congrArg norm hb).symm.trans ((J u).norm_map b)
  have he : (inner ℂ (E B hB u) u).re = inner ℝ a b := by
    rw [norm_add_sq (𝕜 := ℂ), norm_add_sq_real, hna, hnb] at hsum
    change RCLike.re (inner ℂ (E B hB u) u) = _
    linarith
  rw [he, PAM.L2Pairing.inner_eq_integral_mul, ← integral_indicator_one hB]
  apply integral_congr_ae
  filter_upwards [indicatorClass_ae (ν u) B hB,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u) (1 : C(Coordinate, ℝ))] with x hx h1
  rw [hx, h1, ContinuousMap.one_apply, mul_one]
  rfl

theorem coordinateOperator_idempotent (B : Set Coordinate) (hB : MeasurableSet B) :
    (E B hB).comp (E B hB) = E B hB := by
  let P := E B hB
  let D := (P.comp P - P).toLinearMap
  have hsymP : P.toLinearMap.IsSymmetric := coordinateOperator_symmetric
    μ p hp hn hmass hsym r C hu hc hCK B hB
  have hP (x y : H) : inner ℂ (P x) y = inner ℂ x (P y) := hsymP x y
  have hsymD : D.IsSymmetric := by
    intro u v
    change inner ℂ (P (P u) - P u) v = inner ℂ u (P (P v) - P v)
    rw [inner_sub_left, inner_sub_right, hP (P u) v, hP u (P v), hP u v]
  have hd : D = 0 := hsymD.inner_map_self_eq_zero.mp (by
    intro u
    have hreal : (inner ℂ (D u) u).re = 0 := by
      change (inner ℂ (P (P u) - P u) u).re = 0
      rw [inner_sub_left, Complex.sub_re, hP (P u) u]
      change RCLike.re (inner ℂ (P u) (P u)) - (inner ℂ (P u) u).re = 0
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ) (P u)]
      change ‖P u‖ ^ 2 - (inner ℂ (P u) u).re = 0
      rw [show ‖P u‖ ^ 2 = (ν u).real B from
        coordinateApply_norm_sq μ p hp hn hmass hsym r C hu hc hCK B hB u,
        coordinateOperator_re_inner μ p hp hn hmass hsym r C hu hc hCK B hB u, sub_self]
    rw [← hsymD.coe_re_inner_apply_self u, show RCLike.re (inner ℂ (D u) u) = 0 from hreal]
    exact Complex.ofReal_zero)
  ext u : 1
  exact sub_eq_zero.mp (show P (P u) - P u = 0 by
    change D u = 0
    rw [hd, LinearMap.zero_apply])

end BCCK.GeneratorBorelProjection
