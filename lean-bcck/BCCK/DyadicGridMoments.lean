module
public import BCCK.DyadicGridExtension

/-! # Adjacent moments give almost-sure dyadic edge control -/

@[expose] public section
open Finset Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicGridMoments
open DyadicGridLaw DyadicGridExtension

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A moment estimate for neighboring coordinates, uniform on each bounded window. -/
def AdjacentMoments (μ : Measure (ℕ → ℕ → X)) (p q : ℝ) : Prop :=
  ∀ L : ℕ, ∃ C : ℝ≥0, ∀ n k, k < L*2^n →
    ∫⁻ a, edist (a n k) (a n (k+1))^p ∂μ ≤
      (C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^q

variable [SecondCountableTopology X]

private theorem measurable_edge (n k : ℕ) :
    Measurable (fun a : ℕ → ℕ → X ↦ edist (a n k) (a n (k+1))) :=
  ((measurable_pi_apply k).comp (measurable_pi_apply n)).edist
    ((measurable_pi_apply (k+1)).comp (measurable_pi_apply n))

private theorem geometric_weight (p q γ : ℝ) (C : ℝ≥0∞) (L n : ℕ) :
    (L : ℝ≥0∞)*(2:ℝ≥0∞)^n*
      (C*(mesh n : ℝ≥0∞)^q / (((2 : ℝ≥0∞)^(-γ))^n)^p) =
    (L : ℝ≥0∞)*C*((2 : ℝ≥0∞)^(1+γ*p-q))^n := by
  have hc : ∀ (x : ℝ≥0∞) (a : ℝ), (x^n)^a = (x^a)^n := by
    intro x a
    rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]
  have hbase : (1/2 : ℝ≥0∞) = (2 : ℝ≥0∞)^(-1 : ℝ) := by
    rw [ENNReal.rpow_neg_one, one_div]
  have hmesh : (mesh n : ℝ≥0∞) = (1/2 : ℝ≥0∞)^n := by
    simp [mesh, one_div, ENNReal.inv_pow]
  rw [hmesh, hbase, hc, hc, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hrate : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)^((-1 : ℝ)*q) /
      (2 : ℝ≥0∞)^((-γ)*p) = (2 : ℝ≥0∞)^(1+γ*p-q) := by
    nth_rw 1 [← ENNReal.rpow_one (2 : ℝ≥0∞)]
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_sub _ _ (by norm_num) (by norm_num)]
    congr 1
    ring
  rw [← hrate]
  simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  ring

/-- A moment exponent strictly greater than one yields eventual geometric edge bounds. -/
theorem ae_good {μ : Measure (ℕ → ℕ → X)} {p q γ : ℝ}
    (hp : 0 < p) (hγ : 0 < γ) (hgap : 1+γ*p < q)
    (hm : AdjacentMoments μ p q) :
    ∀ᵐ a ∂μ, Good ((2 : ℝ≥0∞)^(-γ)) a := by
  rw [show (fun a : ℕ → ℕ → X ↦ Good ((2 : ℝ≥0∞)^(-γ)) a) =
    (fun a ↦ ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k < L*2^n,
      edist (a n k) (a n (k+1)) ≤ ((2 : ℝ≥0∞)^(-γ))^n) from rfl, ae_all_iff]
  intro L
  obtain ⟨C,hC⟩ := hm L
  let θ : ℝ≥0∞ := (2 : ℝ≥0∞)^(-γ)
  let D (n k : ℕ) : Set (ℕ → ℕ → X) :=
    {a | θ^n ≤ edist (a n k) (a n (k+1))}
  let B (n : ℕ) := ⋃ k ∈ range (L*2^n), D n k
  have hθpos : 0 < θ := ENNReal.rpow_pos (by norm_num) (by norm_num)
  have hθlt : θ < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  have hmarkov (n k : ℕ) (hk : k < L*2^n) :
      μ (D n k) ≤ ((C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^q) / (θ^n)^p := by
    have hpos : 0 < (θ^n)^p := ENNReal.rpow_pos (ENNReal.pow_pos hθpos n)
      (ENNReal.pow_ne_top hθlt.ne_top)
    calc
      _ ≤ μ {a | (θ^n)^p ≤ edist (a n k) (a n (k+1))^p} :=
        measure_mono (fun _ h ↦ ENNReal.rpow_le_rpow h hp.le)
      _ ≤ (∫⁻ a, edist (a n k) (a n (k+1))^p ∂μ) / (θ^n)^p :=
        meas_ge_le_lintegral_div ((measurable_edge n k).pow_const p).aemeasurable hpos.ne'
          (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.pow_ne_top hθlt.ne_top))
      _ ≤ _ := by gcongr; exact hC n k hk
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)^(1+γ*p-q)
  have hr : r < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hgap)
  have hprob (n : ℕ) : μ (B n) ≤ (L : ℝ≥0∞)*(C : ℝ≥0∞)*r^n := by
    calc
      _ ≤ ∑ k ∈ range (L*2^n), μ (D n k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ range (L*2^n), ((C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^q) / (θ^n)^p :=
        sum_le_sum (fun k hk ↦ hmarkov n k (mem_range.mp hk))
      _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        exact geometric_weight p q γ C L n
  have hsum : (∑' n, μ (B n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hprob)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')
  filter_upwards [ae_eventually_notMem hsum] with a ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  refine ⟨N,fun n hn k hk ↦ le_of_lt ?_⟩
  exact lt_of_not_ge fun h ↦ hN n hn (mem_iUnion.mpr
    ⟨k,mem_iUnion.mpr ⟨mem_range.mpr hk,h⟩⟩)

end BCCK.DyadicGridMoments
