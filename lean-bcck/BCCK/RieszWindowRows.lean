module
public import BCCK.RieszHeatRowsJointContinuity
public import BCCK.HeatWindowRows

/-! # Actual colored heat rows on an integrable original time window

The source strict Dalang exponent gives a genuine time L² window in the actual
covariance completion. Only the scalar power-envelope facts are reused from
the white window; no white spatial pairing or order-zero Riesz kernel is used.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
noncomputable section
namespace BCCK.RieszWindowRows

/-- Exact original Gamma coefficient before doubled time is factored out. -/
def coefficient (γ r C : ℝ) : ℝ := C * Real.Gamma (r - 2 * γ) / Real.Gamma r

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
local notation "R" => RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr

/-- Literal source Sobolev heat row on (0,S), zero elsewhere in original real time. -/
def raw (S : ℝ) (x : X) (u : ℝ) : RieszSobolev.Sobolev μ γ p hp :=
  if hu : u ∈ Ioo (0 : ℝ) S then R u hu.1 x else 0

include hcont hC in
/-- Real-time strong measurability is derived from genuine colored row continuity. -/
theorem stronglyMeasurable_raw (S : ℝ) (x : X) :
    StronglyMeasurable (raw μ p hp hn hmass hsym hCK r C hu γ hγ h2γr S x) := by
  have hc : Continuous (fun u : Ioo (0 : ℝ) S ↦ R u u.2.1 x) :=
    (RieszHeatRowsJointContinuity.continuous_row p hp hn hcont r C hC hu μ hmass hsym hCK
      γ hγ h2γr).comp
      (show Continuous (fun u : Ioo (0 : ℝ) S ↦
        ((⟨u.1, u.2.1⟩ : {t : ℝ // 0 < t}), x)) by fun_prop)
  exact hc.stronglyMeasurable.dite stronglyMeasurable_const measurableSet_Ioo

include hC in
omit [TopologicalSpace X] [FirstCountableTopology X] in
/-- The original Gamma/doubled-time bound gives the scalar integrable window envelope. -/
theorem norm_raw_sq_le (S : ℝ) (x : X) (u : ℝ) :
    ‖raw μ p hp hn hmass hsym hCK r C hu γ hγ h2γr S x u‖ ^ 2 ≤
      HeatWindowRows.envelope (r - 2 * γ) (coefficient γ r C) S u := by
  by_cases h : u ∈ Ioo (0 : ℝ) S
  · simp only [raw, dite_eq_left h, HeatWindowRows.envelope, indicator_of_mem h]
    have hb := RieszHeatRows.norm_row_sq_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC u h.1 x
    rw [Real.mul_rpow (by norm_num) h.1.le, show 2 * γ - r = -(r - 2 * γ) by ring] at hb
    simpa only [coefficient, mul_assoc] using hb
  · simp only [raw, dite_eq_right h, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      HeatWindowRows.envelope, indicator_of_notMem h, le_refl]

include hcont hC in
/-- The strict source Dalang exponent proves actual original time L² membership. -/
theorem memLp_raw (hD : 0 < 1 + 2 * γ - r) (S : ℝ) (hS : 0 < S) (x : X) :
    MemLp (raw μ p hp hn hmass hsym hCK r C hu γ hγ h2γr S x) 2 volume := by
  have hm := stronglyMeasurable_raw μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr S x
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (HeatWindowRows.integrable_envelope (r - 2 * γ) (coefficient γ r C) S
    (by linarith) hS).mono ((hm.norm.measurable.pow_const 2).aestronglyMeasurable)
  exact Eventually.of_forall (fun u ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (norm_raw_sq_le μ p hp hn hmass hsym hCK r C hC hu γ hγ h2γr S x u).trans
      (le_abs_self _))

/-- The ACTUAL original real-time L² class of source colored heat rows. -/
def field (hD : 0 < 1 + 2 * γ - r) (S : ℝ) (hS : 0 < S) (x : X) :
    Lp (RieszSobolev.Sobolev μ γ p hp) 2 (volume : Measure ℝ) :=
  (memLp_raw μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS x).toLp
    (raw μ p hp hn hmass hsym hCK r C hu γ hγ h2γr S x)

/-- Actual time representatives recover the original Sobolev rows almost everywhere. -/
theorem field_ae (hD : 0 < 1 + 2 * γ - r) (S : ℝ) (hS : 0 < S) (x : X) :
    field μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS x =ᵐ[volume]
      raw μ p hp hn hmass hsym hCK r C hu γ hγ h2γr S x :=
  (memLp_raw μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS x).coeFn_toLp

include hcont hC in
/-- Every original time section is continuous in its spatial parameter in the actual completion. -/
theorem continuous_raw (S u : ℝ) :
    Continuous (fun x ↦ raw μ p hp hn hmass hsym hCK r C hu γ hγ h2γr S x u) := by
  by_cases h : u ∈ Ioo (0 : ℝ) S
  · simp only [raw, dite_eq_left h]
    exact (RieszHeatRowsJointContinuity.continuous_row p hp hn hcont r C hC hu μ hmass hsym hCK
      γ hγ h2γr).comp
      (show Continuous (fun x : X ↦ ((⟨u, h.1⟩ : {t : ℝ // 0 < t}), x)) by fun_prop)
  · simp only [raw, dite_eq_right h]
    exact continuous_const

local notation "W" => raw μ p hp hn hmass hsym hCK r C hu γ hγ h2γr
local notation "F" => field μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr

include hC in
omit [TopologicalSpace X] [FirstCountableTopology X] in
/-- The SAME genuine integrable envelope controls squared differences in the actual completion. -/
theorem norm_sub_raw_sq_le (S : ℝ) (x y : X) (u : ℝ) :
    ‖W S x u - W S y u‖ ^ 2 ≤
      4 * HeatWindowRows.envelope (r - 2 * γ) (coefficient γ r C) S u := by
  have hx := norm_raw_sq_le μ p hp hn hmass hsym hCK r C hC hu γ hγ h2γr S x u
  have hy := norm_raw_sq_le μ p hp hn hmass hsym hCK r C hC hu γ hγ h2γr S y u
  have hn := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (norm_sub_le (W S x u) (W S y u))
  nlinarith [sq_nonneg (‖W S x u‖ - ‖W S y u‖)]

/-- The genuine time L² distance is the integral of the ORIGINAL source row distances. -/
theorem dist_field_sq (hD : 0 < 1 + 2 * γ - r) (S : ℝ) (hS : 0 < S) (x y : X) :
    dist (F hD S hS x) (F hD S hS y) ^ 2 = ∫ u, ‖W S x u - W S y u‖ ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (F hD S hS x) (F hD S hS y),
    field_ae μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS x,
    field_ae μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD S hS y] with u hsub hx hy
  rw [hsub, Pi.sub_apply, hx, hy, real_inner_self_eq_norm_sq]

/-- The original colored window classes are continuous in space under the STRICT source exponent. -/
theorem continuous_field (hD : 0 < 1 + 2 * γ - r) (S : ℝ) (hS : 0 < S) :
    Continuous (F hD S hS) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  have hi : Continuous (fun x : X ↦ ∫ u, ‖W S x u - W S x₀ u‖ ^ 2) := by
    apply continuous_of_dominated
      (bound := fun u ↦ 4 * HeatWindowRows.envelope (r - 2 * γ) (coefficient γ r C) S u)
    · intro x
      have hm := (stronglyMeasurable_raw μ p hp hn hmass hsym hCK hcont r C hC hu
        γ hγ h2γr S x).sub
        (stronglyMeasurable_raw μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr S x₀)
      exact (hm.norm.measurable.pow_const 2).aestronglyMeasurable
    · intro x
      exact Eventually.of_forall (fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_sub_raw_sq_le μ p hp hn hmass hsym hCK r C hC hu γ hγ h2γr S x x₀ u)
    · exact (HeatWindowRows.integrable_envelope (r - 2 * γ) (coefficient γ r C) S
        (by linarith) hS).const_mul 4
    · exact Eventually.of_forall (fun u ↦
        ((continuous_raw μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr S u).sub
          continuous_const).norm.pow 2)
  have hsquared : Continuous (fun x : X ↦ dist (F hD S hS x) (F hD S hS x₀) ^ 2) := by
    simpa only [dist_field_sq] using hi
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.comp hsquared).continuousAt (x := x₀)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg,
    dist_self, abs_zero] using h.tendsto

end BCCK.RieszWindowRows
