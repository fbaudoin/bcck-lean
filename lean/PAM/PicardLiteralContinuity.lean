module

public import PAM.PicardLiteralTensor
public import PAM.HorizonContinuity
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Strong time continuity of actual literal heat-chain tensors

The moving chronological boundary is product null. Compact domination proves
coordinate L² continuity before any stochastic realization. The graph Markov
majorant then gives locally uniform summable spatial tails.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

namespace PAM.PicardLiteralContinuity

/-- A finite tuple avoids every moving terminal-time boundary almost everywhere. -/
theorem ae_avoid_terminal (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ s ∂PicardLiteralLp.timeMeasure n, ∀ i, s i ≠ t := by
  let : NullSingletonClass HilbertStepEnergy.timeMeasure :=
    ⟨HilbertStepLp.timeMeasure_singleton⟩
  change ∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ HilbertStepEnergy.timeMeasure), ∀ i, s i ≠ t
  exact ae_all_iff.mpr (fun i ↦
    Measure.ae_eval_ne (fun _ : Fin n ↦ HilbertStepEnergy.timeMeasure) i t)

/-- Away from terminal-time hyperplanes, the literal simplex cutoff is locally constant. -/
theorem eventually_mem_simplex_iff (n : ℕ) (t : ℝ≥0) (s : Fin n → ℝ≥0)
    (hs : ∀ i, s i ≠ t) :
    ∀ᶠ u in 𝓝 t, s ∈ PicardLiteralKernel.simplex n u ↔
      s ∈ PicardLiteralKernel.simplex n t := by
  have hi : ∀ i, ∀ᶠ u in 𝓝 t, s i < u ↔ s i < t := by
    intro i
    rcases lt_or_gt_of_ne (hs i) with h | h
    · filter_upwards [eventually_gt_nhds h] with u hu
      simp only [hu, h]
    · filter_upwards [eventually_lt_nhds h] with u hu
      simp only [not_lt.mpr hu.le, not_lt.mpr h.le]
  filter_upwards [eventually_all.mpr hi] with u hu
  simp only [PicardLiteralKernel.simplex, mem_ofPred_eq, hu]

/-- A jointly continuous amplitude has continuous chronological cutoff values
at every tuple away from the moving terminal boundary. -/
theorem continuousAt_simplex_indicator {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (a : (Fin n → ℝ≥0) × ℝ≥0 → E) (ha : Continuous a)
    (t : ℝ≥0) (s : Fin n → ℝ≥0) (hs : ∀ i, s i ≠ t) :
    ContinuousAt (fun u ↦ (PicardLiteralKernel.simplex n u).indicator
      (fun z ↦ a (z, u)) s) t := by
  have he := eventually_mem_simplex_iff n t s hs
  have hc : Continuous (fun u : ℝ≥0 ↦ a (s, u)) :=
    ha.comp (continuous_const.prodMk continuous_id)
  by_cases ht : s ∈ PicardLiteralKernel.simplex n t
  · apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [he] with u hu
    simp only [indicator_of_mem (hu.mpr ht)]
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [he] with u hu
    exact indicator_of_notMem (fun h ↦ ht (hu.mp h)) _

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Each literal tensor contribution varies continuously at almost every time tuple. -/
theorem ae_continuousAt_term (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    ∀ᵐ s ∂PicardLiteralLp.timeMeasure n,
      ContinuousAt (fun u ↦ PicardLiteralSpatial.term G N β f n u x y s) t := by
  filter_upwards [ae_avoid_terminal n t] with s hs
  exact (continuousAt_simplex_indicator n _
    (PicardLiteralKernel.continuous_physicalAmplitude G β f n y x) t s hs).smul_const
      (PicardLiteralSpatial.atom G N n y)


/-- Actual coordinate heat kernels are strongly continuous in terminal time,
including the origin and scalar order zero. No covariance-diagonal bound is needed. -/
theorem continuous_coordinateKernel (β : ℝ) (f : G.Bounded) (n : ℕ)
    (x : V) (y : Fin n → V) :
    Continuous (fun t ↦ PicardLiteralLp.coordinateKernel G N β f n t x y) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let R := t + 1
  have htR : t ≤ R := le_add_of_nonneg_right zero_le_one
  let K : Set ((Fin n → ℝ≥0) × ℝ≥0) :=
    (Set.pi Set.univ (fun _ ↦ Icc 0 R)) ×ˢ Icc 0 R
  have hK : IsCompact K :=
    (isCompact_univ_pi (fun _ ↦ isCompact_Icc)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (PicardLiteralKernel.continuous_physicalAmplitude G β f n y x).continuousOn
  let A := PicardLiteralSpatial.atom G N n y
  let base := (PicardLiteralLp.cube n R).indicator (fun _ ↦ C • A)
  have hbase : MemLp base 2 (PicardLiteralLp.timeMeasure n) :=
    memLp_indicator_const 2
      (MeasurableSet.pi (Set.to_countable univ) (fun _ _ ↦ measurableSet_Ioc)).nullMeasurableSet
      (C • A) (Or.inr (PicardLiteralLp.measure_cube_ne_top n R))
  have hb (u : ℝ≥0) (hu : u ≤ R) (s : Fin n → ℝ≥0) :
      ‖PicardLiteralSpatial.term G N β f n u x y s‖ ≤ ‖base s‖ := by
    by_cases hs : s ∈ PicardLiteralKernel.simplex n u
    · have hsR : s ∈ PicardLiteralLp.cube n R :=
        fun i _ ↦ ⟨(hs.1 i).1, (hs.1 i).2.le.trans hu⟩
      rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
        indicator_of_mem hs, show base s = C • A from indicator_of_mem hsR _]
      rw [norm_smul, norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg A)
      exact (hC (s, u) ⟨fun i _ ↦ ⟨(hs.1 i).1.le, (hs.1 i).2.le.trans hu⟩,
        ⟨bot_le, hu⟩⟩).trans (le_abs_self C)
    · rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
        indicator_of_notMem hs, zero_smul, norm_zero]
      exact norm_nonneg _
  let cut := fun u s ↦ PicardLiteralSpatial.term G N β f n (min u R) x y s
  let ref := PicardLiteralSpatial.term G N β f n t x y
  have hcap : Tendsto (fun u : ℝ≥0 ↦ min u R) (𝓝 t) (𝓝 t) := by
    simpa only [min_eq_left htR] using
      (show Continuous (fun u : ℝ≥0 ↦ min u R) from
        continuous_id.min continuous_const).continuousAt.tendsto (x := t)
  have heLp : Tendsto (fun u ↦ eLpNorm (cut u - ref) 2
      (PicardLiteralLp.timeMeasure n)) (𝓝 t) (𝓝 0) := by
    apply HorizonContinuity.tendsto_eLpNorm_zero _ (fun s ↦ (2 : ℝ) • base s)
      (hbase.const_smul (2 : ℝ))
    · intro u
      exact (PicardLiteralSpatial.stronglyMeasurable_term G N β f n (min u R) x y
        ).aestronglyMeasurable.sub
          (PicardLiteralSpatial.stronglyMeasurable_term G N β f n t x y).aestronglyMeasurable
    · intro u s
      calc
        ‖(cut u - ref) s‖ ≤ ‖cut u s‖ + ‖ref s‖ := norm_sub_le _ _
        _ ≤ ‖base s‖ + ‖base s‖ := add_le_add
          (hb (min u R) (min_le_right _ _) s) (hb t htR s)
        _ = ‖(2 : ℝ) • base s‖ := by rw [norm_smul]; norm_num; ring
    · filter_upwards [ae_continuousAt_term G N β f n t x y] with s hs
      simpa only [cut, ref, Pi.sub_apply, Function.comp_apply, sub_self] using
        (hs.tendsto.comp hcap).sub
        (tendsto_const_nhds (x := ref s))
  have htarget : Tendsto
      (fun u ↦ PicardLiteralLp.coordinateKernel G N β f n (min u R) x y) (𝓝 t)
      (𝓝 (PicardLiteralLp.coordinateKernel G N β f n t x y)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    apply heLp.congr'
    apply Eventually.of_forall
    intro u
    exact (eLpNorm_congr_ae
      ((PicardLiteralLp.coordinateKernel_ae_eq G N β f n (min u R) x y).sub
        (PicardLiteralLp.coordinateKernel_ae_eq G N β f n t x y))).symm
  apply htarget.congr'
  filter_upwards [eventually_lt_nhds (lt_add_one t)] with u hu
  rw [min_eq_left hu.le]


/-- Deterministic tensor transport preserves coordinate time continuity,
without any covariance-diagonal bound. -/
theorem continuous_coordinate (β : ℝ) (f : G.Bounded) (n : ℕ)
    (x : V) (y : Fin n → V) :
    Continuous (fun t ↦ PicardLiteralTensor.coordinate G N β f n t x y) :=
  (TensorTimePower.equivalence (PicardLiteralSpatial.Spatial G N) n).symm.continuous.comp
    (continuous_coordinateKernel G N β f n x y)

/-- One static graph heat weight dominates a coordinate term on an entire
finite terminal-time horizon, in the original covariance norm. -/
theorem norm_term_le_on_horizon (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ z, N.covariance z z ≤ L) (f : G.Bounded) (n : ℕ)
    (R t : ℝ≥0) (ht : t ≤ R) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0) :
    ‖PicardLiteralSpatial.term G N β f n t x y s‖ ≤
      PicardLiteralSum.coefficient G β L f n R * PicardLiteralBounds.weight G R n y x := by
  by_cases hs : s ∈ PicardLiteralKernel.simplex n t
  · rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
      indicator_of_mem hs, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (|β| ^ n * ‖f‖ * Real.exp ((n : ℝ) * R) *
          PicardLiteralBounds.weight G R n y x) * Real.sqrt L ^ n := by
        apply mul_le_mul
        · exact PicardLiteralBounds.abs_physicalAmplitude_le G β f R n s y t ht x hs
        · exact PicardLiteralSum.norm_atom_le G N L hL hd n y
        · exact norm_nonneg _
        · exact mul_nonneg (by positivity) (PicardLiteralBounds.weight_nonneg G R n y x)
      _ = _ := by unfold PicardLiteralSum.coefficient; ring
  · rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
      indicator_of_notMem hs, zero_smul, norm_zero]
    exact mul_nonneg (PicardLiteralSum.coefficient_nonneg G β L f n R)
      (PicardLiteralBounds.weight_nonneg G R n y x)

/-- The actual coordinate L² norms have locally uniform summable spatial tails.
This is a convergence majorant, with no claim of a sharp chaos estimate. -/
theorem norm_coordinateKernel_le_on_horizon (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ z, N.covariance z z ≤ L) (f : G.Bounded) (n : ℕ)
    (R t : ℝ≥0) (ht : t ≤ R) (x : V) (y : Fin n → V) :
    ‖PicardLiteralLp.coordinateKernel G N β f n t x y‖ ≤
      (PicardLiteralSum.coefficient G β L f n R * PicardLiteralBounds.weight G R n y x) *
        ‖PicardLiteralSum.cubeIndicator n R‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [PicardLiteralLp.coordinateKernel_ae_eq G N β f n t x y,
    PicardLiteralSum.cubeIndicator_ae_eq n R] with s hs hc
  rw [hs, hc]
  by_cases hsimplex : s ∈ PicardLiteralKernel.simplex n t
  · have hcube : s ∈ PicardLiteralLp.cube n R :=
      fun i _ ↦ ⟨(hsimplex.1 i).1, (hsimplex.1 i).2.le.trans ht⟩
    rw [indicator_of_mem hcube, norm_one, mul_one]
    exact norm_term_le_on_horizon G N β L hL hd f n R t ht x y s
  · rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
      indicator_of_notMem hsimplex, zero_smul, norm_zero]
    exact mul_nonneg (mul_nonneg (PicardLiteralSum.coefficient_nonneg G β L f n R)
      (PicardLiteralBounds.weight_nonneg G R n y x)) (norm_nonneg _)

/-- The actual unconditional spatial heat-chain sum is strongly continuous in
terminal time. The diagonal bound is used only to control the spatial tails. -/
theorem continuous_kernel (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ z, N.covariance z z ≤ L)
    (f : G.Bounded) (n : ℕ) (x : V) :
    Continuous (fun t ↦ PicardLiteralSum.kernel G N β f n t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let R := t + 1
  let C := PicardLiteralSum.coefficient G β L f n R * ‖PicardLiteralSum.cubeIndicator n R‖
  have hs : Summable (fun y : Fin n → V ↦ C * PicardLiteralBounds.weight G R n y x) :=
    (PicardLiteralBounds.summable_weight G R n x).1.mul_left C
  have hc : Continuous (fun u : ℝ≥0 ↦ ∑' y : Fin n → V,
      PicardLiteralLp.coordinateKernel G N β f n (min u R) x y) := by
    apply continuous_tsum (fun y ↦ (continuous_coordinateKernel G N β f n x y).comp
      (continuous_id.min continuous_const)) hs
    intro y u
    convert norm_coordinateKernel_le_on_horizon G N β L hL hd f n R (min u R)
      (min_le_right _ _) x y using 1
    dsimp [C]
    ring
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (lt_add_one t)] with u hu
  rw [show min u R = u from min_eq_left hu.le]
  rfl

/-- The literal unsymmetrized tensor is strongly continuous before applying
any stochastic integral or identifying any Picard term. -/
theorem continuous_ordered (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ z, N.covariance z z ≤ L)
    (f : G.Bounded) (n : ℕ) (x : V) :
    Continuous (fun t ↦ PicardLiteralTensor.ordered G N β f n t x) :=
  (TensorTimePower.equivalence (PicardLiteralSpatial.Spatial G N) n).symm.continuous.comp
    (continuous_kernel G N β L hL hd f n x)

/-- The original finite extended diagonal supremum suffices for strong
continuity of the actual literal ordered tensor. -/
theorem continuous_ordered_of_diagonalBound_lt_top (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (x : V) :
    Continuous (fun t ↦ PicardLiteralTensor.ordered G N β f n t x) :=
  continuous_ordered G N β (Covariance.diagonalBound N.covariance).toReal
    Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin) f n x

end PAM.PicardLiteralContinuity
