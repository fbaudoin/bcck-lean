module
public import BCCK.RieszHeatRows

/-! # Actual colored heat rows vary jointly in positive time and space

The literal Gamma-normalized mixed-row integral is continuous by a genuine
integrable Mellin envelope on positive-time neighborhoods. It then controls
the distance in the ACTUAL source covariance completion, including x=y.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.RieszHeatRowsJointContinuity
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (r C : ℝ) (hC : 0 ≤ C)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

/-- The literal normalized shifted heat integral, at actual original spatial endpoints. -/
def covariance (δ a : ℝ) (x y : X) : ℝ :=
  (Real.Gamma δ)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (δ - 1) * p (a + u) x y

include hp hn hcont hC hu in
/-- Positive-time joint continuity is proved using an integrable original Mellin majorant. -/
theorem continuous_covariance (δ : ℝ) (hδ : 0 < δ) (hδr : δ < r) :
    Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ covariance p δ q.1 q.2.1 q.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  have ha : 0 < q₀.1.val / 2 := half_pos q₀.1.2
  have hi : IntegrableOn (fun u : ℝ ↦ C * (u ^ (δ - 1) * (u + q₀.1.val / 2) ^ (-r)))
      (Ioi 0) :=
    (PAM.MellinPowerIntegral.integrable_shift δ r (q₀.1.val / 2) hδ hδr ha).const_mul C
  have hc : ContinuousAt (fun q : {t : ℝ // 0 < t} × (X × X) ↦
      ∫ u in Ioi (0 : ℝ), u ^ (δ - 1) * p (q.1 + u) q.2.1 q.2.2) q₀ := by
    apply continuousAt_of_dominated
      (bound := fun u ↦ C * (u ^ (δ - 1) * (u + q₀.1.val / 2) ^ (-r)))
    · apply Eventually.of_forall
      intro q
      have hm : Measurable (fun u : ℝ ↦ u ^ (δ - 1) * p (q.1.val + u) q.2.1 q.2.2) :=
        (measurable_id.pow_const (δ - 1)).mul
        (hp.comp ((measurable_const.add measurable_id).prodMk measurable_const))
      exact hm.aestronglyMeasurable
    · have ht := ((continuous_subtype_val.comp continuous_fst).tendsto q₀).eventually
        (eventually_gt_nhds (half_lt_self q₀.1.2))
      filter_upwards [ht] with q hq
      change q₀.1.val / 2 < q.1.val at hq
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu₀
      have hsum : 0 < q.1.val + u := add_pos q.1.2 hu₀
      have he := Real.rpow_le_rpow_of_nonpos (add_pos hu₀ ha)
        (show u + q₀.1.val / 2 ≤ q.1.val + u by linarith) (by linarith : -r ≤ 0)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu₀.le _),
        Real.norm_eq_abs, abs_of_nonneg (hn _ hsum _ _)]
      calc
        _ ≤ u ^ (δ - 1) * (C * (q.1.val + u) ^ (-r)) :=
          mul_le_mul_of_nonneg_left (hu _ hsum _ _) (Real.rpow_nonneg hu₀.le _)
        _ ≤ u ^ (δ - 1) * (C * (u + q₀.1.val / 2) ^ (-r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hC)
            (Real.rpow_nonneg hu₀.le _)
        _ = _ := by ring
    · exact hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu₀
      exact (continuous_const.mul (hcont.comp
        (show Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦
          ((⟨q.1.val + u, add_pos q.1.2 hu₀⟩ : {t : ℝ // 0 < t}), q.2)) by
            fun_prop))).continuousAt
  exact hc.const_mul _

variable (μ : Measure X) [SigmaFinite μ]
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
local notation "R" => RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr

include hC in
omit [TopologicalSpace X] [FirstCountableTopology X] in
/-- Actual covariance-completion row distances have the genuine mixed-time quadratic formula. -/
theorem dist_rows_sq (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    dist (R s hs x) (R t ht y) ^ 2 =
      covariance p (2 * γ) (s + s) x x - 2 * covariance p (2 * γ) (s + t) x y +
        covariance p (2 * γ) (t + t) y y := by
  rw [dist_eq_norm, norm_sub_sq_real,
    RieszHeatRows.norm_row_sq_eq μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC s hs x,
    RieszHeatRows.norm_row_sq_eq μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC t ht y,
    RieszHeatRows.inner_rows μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC s t hs ht x y]
  simp only [covariance, two_mul]

include hcont hC in
/-- Original positive-time heat continuity yields joint continuity in the ACTUAL Sobolev space. -/
theorem continuous_row :
    Continuous (fun q : {t : ℝ // 0 < t} × X ↦ R q.1 q.1.2 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  have hcov := continuous_covariance p hp hn hcont r C hC hu (2 * γ)
    (mul_pos two_pos hγ) h2γr
  have hd : Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      covariance p (2 * γ) (q.1 + q.1) q.2 q.2) :=
    hcov.comp (show Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      ((⟨q.1 + q.1, add_pos q.1.2 q.1.2⟩ : {t : ℝ // 0 < t}), (q.2, q.2))) by fun_prop)
  have hc : Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      covariance p (2 * γ) (q.1 + q₀.1) q.2 q₀.2) :=
    hcov.comp (show Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      ((⟨q.1 + q₀.1, add_pos q.1.2 q₀.1.2⟩ : {t : ℝ // 0 < t}),
        (q.2, q₀.2))) by fun_prop)
  have hsquared : Continuous (fun q : {t : ℝ // 0 < t} × X ↦
      dist (R q.1 q.1.2 q.2) (R q₀.1 q₀.1.2 q₀.2) ^ 2) := by
    simp_rw [dist_rows_sq p hp hn r C hC hu μ hmass hsym hCK γ hγ h2γr]
    exact (hd.sub (hc.const_mul 2)).add continuous_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.comp hsquared).continuousAt (x := q₀)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg,
    dist_self, abs_zero] using h.tendsto

end BCCK.RieszHeatRowsJointContinuity
