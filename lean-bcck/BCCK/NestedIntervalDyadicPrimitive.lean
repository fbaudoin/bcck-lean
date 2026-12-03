module

public import BCCK.NestedIntervalDyadicSlopes
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounded dyadic graph energy gives an actual square-integrable derivative -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.NestedIntervalDyadicEnergy

private theorem positive_step {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < step R n := by
  unfold step
  positivity

private theorem grid_end (R : ℝ) (n : ℕ) : vertex R n (2^n) = R := by
  unfold vertex step
  rw [Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private theorem grid_mono {R : ℝ} (hR : 0 < R) (n : ℕ) : Monotone (vertex R n) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (positive_step hR n).le

private theorem cell_subset {R : ℝ} (hR : 0 < R) (n k : ℕ) (hk : k < 2^n) :
    slopeCell R n k ⊆ Ioc 0 R := by
  intro x hx
  change vertex R n k < x ∧ x ≤ vertex R n (k+1) at hx
  have hv : 0 ≤ vertex R n k := mul_nonneg (Nat.cast_nonneg k) (positive_step hR n).le
  have hr := (grid_mono hR n) (Nat.succ_le_of_lt hk)
  rw [grid_end] at hr
  exact ⟨hv.trans_lt hx.1, hx.2.trans hr⟩

private theorem slopes_ae_zero_off {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioc 0 R → slopes R f n x = 0 := by
  have hsum := Lp.coeFn_finsetSum (Finset.range (2^n))
    (fun k ↦ edgeSlope R f n k • cellOne R n k)
  have hcell (k : ℕ) : (cellOne R n k : ℝ → ℝ) =ᵐ[volume]
      (slopeCell R n k).indicator (fun _ ↦ (1:ℝ)) := by
    unfold cellOne
    exact indicatorConstLp_coeFn
  filter_upwards [hsum, ae_all_iff.mpr hcell,
    ae_all_iff.mpr (fun k ↦ Lp.coeFn_smul (edgeSlope R f n k) (cellOne R n k))] with x h hx hs
  intro hx'
  change slopes R f n x = (∑ k ∈ Finset.range (2^n),
    ((edgeSlope R f n k • cellOne R n k : ScalarL2) : ℝ → ℝ)) x at h
  rw [h, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have hn : x ∉ slopeCell R n k := fun h' ↦ hx' (cell_subset hR n k (Finset.mem_range.mp hk) h')
  rw [hs k]
  change edgeSlope R f n k * cellOne R n k x = 0
  rw [hx k, indicator_of_notMem hn, mul_zero]

private theorem limit_ae_zero_off {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) (g : ScalarL2)
    (hg : Tendsto (slopes R f) atTop (𝓝 g)) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioc 0 R → g x = 0 := by
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  filter_upwards [hφ, ae_all_iff.mpr (slopes_ae_zero_off hR f)] with x hx hn
  intro hx'
  have hh : (fun n ↦ slopes R f (φ n) x) = fun _ ↦ (0:ℝ) := funext fun n ↦ hn (φ n) hx'
  rw [hh] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

private theorem primitive_at_dyadic_vertex {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ)
    (g : ScalarL2) (hg : Tendsto (slopes R f) atTop (𝓝 g)) (n k : ℕ) (hk : k ≤ 2^n) :
    f (vertex R n k) = f 0 + ∫ x in 0..vertex R n k, g x := by
  have hI (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_iff.mpr (((Lp.memLp g).locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
  let V := vertex R n
  have hcell (j : ℕ) (hj : j < k) :
      (∫ x in V j..V (j+1), g x) = f (V (j+1)) - f (V j) := by
    have hlim := ((continuous_const.inner continuous_id :
      Continuous (fun g : ScalarL2 ↦ ⟪cellOne R n j, g⟫_ℝ)).continuousAt.tendsto).comp hg
    have he : (fun m : ℕ ↦ ⟪cellOne R n j, slopes R f m⟫_ℝ) =ᶠ[atTop]
        fun _ ↦ f (V (j+1)) - f (V j) := by
      filter_upwards [eventually_ge_atTop n] with m hm
      exact inner_cell_slopes hR f hm (hj.trans_le hk)
    have hh := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)
    rw [intervalIntegral.integral_of_le (grid_mono hR n (Nat.le_succ _))]
    have hrow := L2.inner_indicatorConstLp_one (𝕜 := ℝ)
      (μ := (volume : Measure ℝ)) (s := slopeCell R n j) measurableSet_Ioc
      (by rw [slopeCell, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) g
    exact hrow.symm.trans hh
  have hv0 : V 0 = 0 := by simp [V, vertex]
  have hsum : (∑ j ∈ Finset.range k, ∫ x in V j..V (j+1), g x) = ∫ x in 0..V k, g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ ↦ hI _ _), hv0]
  change f (V k) = f 0 + (∫ x in 0..V k, g x)
  rw [← hsum]
  have ht : (∑ j ∈ Finset.range k, ∫ x in V j..V (j+1), g x) =
      ∑ j ∈ Finset.range k, (f (V (j+1)) - f (V j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hcell j (Finset.mem_range.mp hj)
  rw [ht]
  change f (V k) = f 0 + ∑ j ∈ Finset.range k, ((f ∘ V) (j+1) - (f ∘ V) j)
  rw [Finset.sum_range_sub (f ∘ V)]
  change f (V k) = f 0 + (f (V k) - f (V 0))
  rw [hv0]
  ring

private theorem primitive_eq {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 R))
    (g : ScalarL2) (hg : Tendsto (slopes R f) atTop (𝓝 g)) (x : ℝ) (hx : x ∈ Icc 0 R) :
    f x = f 0 + ∫ r in 0..x, g r := by
  let b (n : ℕ) := Nat.floor (x / step R n)
  let V (n : ℕ) := vertex R n (b n)
  have hb (n : ℕ) : b n ≤ 2^n := by
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ (positive_step hR n)]
    change x ≤ vertex R n (2^n)
    rw [grid_end]
    exact hx.2
  have hleft (n : ℕ) : V n ≤ x :=
    (le_div_iff₀ (positive_step hR n)).mp (Nat.floor_le (div_nonneg hx.1 (positive_step hR n).le))
  have hright (n : ℕ) : x < V n + step R n := by
    have h := (div_lt_iff₀ (positive_step hR n)).mp (Nat.lt_floor_add_one (x / step R n))
    change x < ((b n : ℝ) + 1) * step R n at h
    rwa [add_mul, one_mul] at h
  have hmem (n : ℕ) : V n ∈ Icc 0 R :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (positive_step hR n).le, (hleft n).trans hx.2⟩
  have hzero : Tendsto (step R) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ ((2:ℝ)^n)⁻¹) atTop (𝓝 (0:ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    change Tendsto (fun n : ℕ ↦ R / (2:ℝ)^n) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, mul_zero] using h.const_mul R
  have hlim : Tendsto V atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with n hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hleft n))]
    rw [Real.dist_eq, sub_zero, abs_of_pos (positive_step hR n)] at hn
    linarith [hright n]
  have he : Tendsto V atTop (𝓝[Icc 0 R] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hmem⟩
  have hfLim := (hf x hx).tendsto.comp he
  have hI (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_iff.mpr (((Lp.memLp g).locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
  have hc : Continuous (fun x ↦ f 0 + ∫ r in 0..x, g r) :=
    continuous_const.add (intervalIntegral.continuous_primitive hI 0)
  have hgLim := hc.continuousAt.tendsto.comp hlim
  have hh : (f ∘ V) = (fun x ↦ f 0 + ∫ r in 0..x, g r) ∘ V :=
    funext fun n ↦ primitive_at_dyadic_vertex hR f g hg n (b n) (hb n)
  rw [hh] at hfLim
  exact tendsto_nhds_unique hfLim hgLim

/-- On a closed interval a continuous function of bounded dyadic energy is the
primitive of the strong \(L^2\) slope limit, with exact energy and almost-everywhere derivative. -/
theorem exists_L2_derivative_of_bdd_graphEnergy {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 R)) (hbound : BddAbove (Set.range (graphEnergy R f))) :
    ∃ g : ScalarL2, Tendsto (slopes R f) atTop (𝓝 g) ∧
      (∀ x ∈ Icc 0 R, f x = f 0 + ∫ r in 0..x, g r) ∧
      (∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo 0 R), HasDerivAt f (g x) x) ∧
      Tendsto (graphEnergy R f) atTop (𝓝 (∫ r in Ioc 0 R, (g r)^2)) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_slopes hR f hbound)
  have hprimitive := primitive_eq hR f hf g hg
  refine ⟨g, hg, hprimitive, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    have hi : LocallyIntegrable (g : ℝ → ℝ) volume := (Lp.memLp g).locallyIntegrable (by norm_num)
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi] with x hx
    intro hxx
    have h := (hx 0).const_add (f 0)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hxx] with y hy
    exact hprimitive y (Ioo_subset_Icc_self hy)
  · have hPow : Continuous (fun z : ScalarL2 ↦ ‖z‖^2) := continuous_norm.pow 2
    have hlim := hPow.continuousAt.tendsto.comp hg
    have hd : (fun n ↦ ‖slopes R f n‖^2) = graphEnergy R f := funext (norm_sq_slopes hR f)
    change Tendsto (fun n ↦ ‖slopes R f n‖^2) atTop (𝓝 (‖g‖^2)) at hlim
    rw [hd] at hlim
    have hwe : ‖g‖^2 = ∫ x : ℝ, (g x)^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hwe] at hlim
    have hI : Integrable (fun x : ℝ ↦ (g x)^2) volume := by
      simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using
        (L2.integrable_inner (𝕜 := ℝ) g g)
    have hsplit := integral_add_compl (measurableSet_Ioc (a := (0:ℝ)) (b := R)) hI
    have hzero : (∫ x in (Ioc (0:ℝ) R)ᶜ, (g x)^2) = 0 := by
      apply integral_eq_zero_of_ae
      change ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioc 0 R)ᶜ, (g x)^2 = 0
      rw [ae_restrict_iff' measurableSet_Ioc.compl]
      filter_upwards [limit_ae_zero_off hR f g hg] with x hx hxx
      rw [hx hxx]
      norm_num
    rw [hzero, add_zero] at hsplit
    rwa [hsplit]

end BCCK.NestedIntervalDyadicEnergy
