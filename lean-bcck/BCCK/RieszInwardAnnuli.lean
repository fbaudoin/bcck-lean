module

public import BCCK.RieszBallPotential
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The original inward dyadic annuli and the Riesz power integral -/

@[expose] public section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.RieszInwardAnnuli

variable {X : Type*} [MetricSpace X]

def radius (r : ℝ) (j : ℕ) : ℝ := (1/2:ℝ)^j * r

def shell (z : X) (r : ℝ) (j : ℕ) : Set X := ball z (radius r j) \ ball z (radius r (j+1))

theorem mem_shell (z y : X) (r : ℝ) (j : ℕ) :
    y ∈ shell z r j ↔ radius r (j+1) ≤ dist y z ∧ dist y z < radius r j := by
  simp only [shell, Set.mem_sdiff, mem_ball, not_lt]
  exact and_comm

private theorem radius_pos {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 < radius r j := by
  unfold radius
  positivity

private theorem radius_antitone {r : ℝ} (hr : 0 ≤ r) : Antitone (radius r) := by
  apply antitone_nat_of_succ_le
  intro j
  unfold radius
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem radius_tendsto (r : ℝ) : Tendsto (radius r) atTop (𝓝 0) := by
  unfold radius
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).mul_const r

theorem shell_disjoint (z : X) {r : ℝ} (hr : 0 ≤ r) :
    Pairwise (fun n m : ℕ ↦ Disjoint (shell z r n) (shell z r m)) := by
  have aux (n m : ℕ) (h : n < m) : Disjoint (shell z r n) (shell z r m) := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have h₁ := (mem_shell z y r n).mp hy
    have h₂ := (mem_shell z y r m).mp hy'
    exact (not_lt_of_ge ((radius_antitone hr (Nat.succ_le_of_lt h)).trans h₁.1)) h₂.2
  intro n m h
  rcases lt_or_gt_of_ne h with hnm | hmn
  · exact aux n m hnm
  · exact (aux m n hmn).symm

/-- Inward dyadic annuli partition the punctured original ball. -/
theorem iUnion_shell (z : X) {r : ℝ} (hr : 0 < r) :
    (⋃ j : ℕ, shell z r j) = ball z r \ {z} := by
  ext y
  constructor
  · rintro hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have hdist := (mem_shell z y r j).mp hj
    have hle : radius r j ≤ r := by simpa [radius] using radius_antitone hr.le (Nat.zero_le j)
    exact ⟨hdist.2.trans_le hle, dist_pos.mp ((radius_pos hr (j+1)).trans_le hdist.1)⟩
  · rintro ⟨hy,hne⟩
    have hdist : 0 < dist y z := dist_pos.mpr hne
    have hex : ∃ n : ℕ, radius r n ≤ dist y z :=
      (((radius_tendsto r).eventually_lt_const hdist).mono fun _ h ↦ h.le).exists
    have hzero : Nat.find hex ≠ 0 := by
      intro hh
      have hd := Nat.find_spec hex
      rw [hh] at hd
      have hab : dist y z < r := hy
      simp [radius, not_le.mpr hab] at hd
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    refine mem_iUnion.mpr ⟨n, (mem_shell z y r n).mpr ⟨?_,?_⟩⟩
    · simpa only [hn] using Nat.find_spec hex
    · exact lt_of_not_ge (Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self n))

variable [MeasurableSpace X] [BorelSpace X]

/-- The manuscript's geometric series, with its exact ratio and sum. -/
theorem geometric {s : ℝ} (hs : 0 < s) :
    Summable (fun j : ℕ ↦ (2:ℝ)^(-((j:ℝ)*s))) ∧
      (∑' j : ℕ, (2:ℝ)^(-((j:ℝ)*s))) = (1-(2:ℝ)^(-s))⁻¹ := by
  have h₀ : 0 ≤ (2:ℝ)^(-s) := by positivity
  have h₁ : (2:ℝ)^(-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have he (j : ℕ) : (2:ℝ)^(-((j:ℝ)*s)) = ((2:ℝ)^(-s))^j := by
    rw [show -((j:ℝ)*s) = (-s)*(j:ℝ) by ring, Real.rpow_mul_natCast (by norm_num)]
  simp_rw [he]
  exact ⟨summable_geometric_of_lt_one h₀ h₁, tsum_geometric_of_lt_one h₀ h₁⟩

private theorem annular_factor (r s dh b C : ℝ) (hr : 0 < r) (j : ℕ) :
    b * (radius r (j+1))^(s-dh) * (C*(radius r j)^dh) =
      (b*C*(1/2:ℝ)^(s-dh))*r^s*(2:ℝ)^(-((j:ℝ)*s)) := by
  have hRadius : radius r (j+1) = (1/2:ℝ)*radius r j := by
    unfold radius
    rw [pow_succ']
    ring
  rw [hRadius, Real.mul_rpow (by norm_num) (radius_pos hr j).le]
  calc
    _ = (b*C*(1/2:ℝ)^(s-dh))*((radius r j)^(s-dh)*(radius r j)^dh) := by ring
    _ = _ := by
      rw [← Real.rpow_add (radius_pos hr j), sub_add_cancel]
      unfold radius
      rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_natCast_mul (by norm_num)]
      have he : (1/2:ℝ)^((j:ℝ)*s) = (2:ℝ)^(-((j:ℝ)*s)) := by
        rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      rw [he]
      ring

/-- The Ahlfors near estimate, proved by partitioning the punctured ball and
summing the original shell integrals. The bound on the integrand is only
required off the diagonal. -/
theorem near_lintegral (μ : Measure X) (dh C s b : ℝ)
    (hs : 0 < s) (he : s < dh) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hVol : ∀ x : X, ∀ R > 0, μ (ball x R) ≤ ENNReal.ofReal (C * R^dh))
    (z : X) (r : ℝ) (hr : 0 < r) (K : X → ℝ≥0∞)
    (hK : ∀ y ≠ z, K y ≤ ENNReal.ofReal (b * dist z y^(s-dh))) :
    (∫⁻ y in ball z r, K y ∂μ) ≤
      ENNReal.ofReal ((b*C*(1/2:ℝ)^(s-dh))*r^s * ∑' j : ℕ, (2:ℝ)^(-((j:ℝ)*s))) := by
  let : NullSingletonClass μ := AhlforsMeasure.nullSingletonClass dh C (hs.trans he) hVol
  have hnd : ball z r =ᵐ[μ] ball z r \ {z} := by
    filter_upwards [μ.ae_ne z] with y hy
    exact propext ⟨fun h ↦ ⟨h,hy⟩, fun h ↦ h.1⟩
  rw [Measure.restrict_congr_set hnd, ← iUnion_shell z hr]
  have hsm (j : ℕ) : MeasurableSet (shell z r j) := measurableSet_ball.diff measurableSet_ball
  rw [lintegral_iUnion (s := shell z r) hsm (shell_disjoint z hr.le)]
  let W : ℝ := (b*C*(1/2:ℝ)^(s-dh))*r^s
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hB (j : ℕ) : (∫⁻ y in shell z r j, K y ∂μ) ≤
      ENNReal.ofReal (W * (2:ℝ)^(-((j:ℝ)*s))) := by
    have hconst : (∫⁻ y in shell z r j, K y ∂μ) ≤
      ENNReal.ofReal (b * (radius r (j+1))^(s-dh)) * μ (shell z r j) := by
      rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hsm j)] with y hy
      have hdist := (mem_shell z y r j).mp hy
      have hne : y ≠ z := dist_pos.mp ((radius_pos hr (j+1)).trans_le hdist.1)
      refine (hK y hne).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hb))
      rw [dist_comm z y]
      exact Real.rpow_le_rpow_of_nonpos (radius_pos hr (j+1)) hdist.1 (sub_nonpos.mpr he.le)
    have hv := (measure_mono (sdiff_subset : shell z r j ⊆ ball z (radius r j))).trans
      (hVol z _ (radius_pos hr j))
    refine (hconst.trans (mul_le_mul' le_rfl hv)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hb (Real.rpow_nonneg (radius_pos hr (j+1)).le _)),
      annular_factor r s dh b C hr j]
  have hS := (geometric hs).1
  have hSum : Summable (fun j : ℕ ↦ W*(2:ℝ)^(-((j:ℝ)*s))) := hS.mul_left W
  calc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (W * (2:ℝ)^(-((j:ℝ)*s))) := tsum_le_tsum hB
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hSum, tsum_mul_left]

end BCCK.RieszInwardAnnuli
