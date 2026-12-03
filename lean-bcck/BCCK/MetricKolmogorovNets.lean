module
public import Mathlib.Topology.MetricSpace.CoveringExponent


/-! # Actual finite dyadic nets from covering numbers

Pinned minimal covers construct internal finite nets with their actual minimal
cardinalities. A finite covering-exponent bound gives explicit dyadic cardinal
bounds. This is deterministic metric geometry; stochastic chaining and the
source Ahlfors application remain separate obligations.
-/

@[expose] public section

open Set
open scoped NNReal ENNReal
namespace BCCK.MetricKolmogorovNets
variable {T : Type*} [PseudoEMetricSpace T] {A : Set T} {c : ℝ≥0∞} {d : ℝ}

theorem finite_net (hA : Metric.HasCoveringExponent A c d) (hc : c ≠ ⊤) (hd : 0 ≤ d)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ F : Finset T, (↑F : Set T) ⊆ A ∧
      (∀ t ∈ A, ∃ s ∈ F, edist t s ≤ (ε : ℝ≥0∞)) ∧
      (F.card : ℕ∞) = Metric.coveringNumber ε A := by
  classical
  have hn := hA.coveringNumber_ne_top hε.ne' hc hd
  let hf := Metric.finite_minimalCover (ε := ε) (A := A)
  refine ⟨hf.toFinset, ?_, ?_, ?_⟩
  · intro t ht
    exact Metric.minimalCover_subset (hf.mem_toFinset.mp ht)
  · intro t ht
    obtain ⟨s, hs, hd⟩ := Metric.isCover_minimalCover hn ht
    exact ⟨s, hf.mem_toFinset.mpr hs, hd⟩
  · exact hf.encard_eq_coe_toFinset_card.symm.trans (Metric.encard_minimalCover hn)

theorem finite_net_bound (hA : Metric.HasCoveringExponent A c d) (hc : c ≠ ⊤) (hd : 0 ≤ d)
    (ε : ℝ≥0) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ F : Finset T, (↑F : Set T) ⊆ A ∧
      (∀ t ∈ A, ∃ s ∈ F, edist t s ≤ (ε : ℝ≥0∞)) ∧
      (F.card : ℝ≥0∞) ≤ (c + 1) * (ε : ℝ≥0∞)⁻¹ ^ d := by
  obtain ⟨F, hF, hcover, hcard⟩ := finite_net hA hc hd ε hε
  refine ⟨F, hF, hcover, ?_⟩
  have he : (F.card : ℝ≥0∞) = (Metric.coveringNumber ε A : ℝ≥0∞) := by exact_mod_cast hcard
  rw [he]
  by_cases hεD : (ε : ℝ≥0∞) ≤ Metric.ediam A
  · exact (hA.coveringNumber_le ε hεD).trans (by gcongr; exact le_add_of_nonneg_right zero_le)
  · have hcover : Metric.coveringNumber ε A ≤ 1 :=
      Metric.coveringNumber_le_one_of_ediam_le (le_of_lt (lt_of_not_ge hεD))
    have hbase : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ := ENNReal.one_le_inv.mpr (by exact_mod_cast hε1)
    have hp : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ d := by
      simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hbase hd
    have hc1 : (1 : ℝ≥0∞) ≤ c + 1 := le_add_of_nonneg_left zero_le
    calc
      _ ≤ 1 := by exact_mod_cast hcover
      _ = (1 : ℝ≥0∞) * 1 := by simp
      _ ≤ _ := mul_le_mul' hc1 hp

theorem exists_dyadic_nets (hA : Metric.HasCoveringExponent A c d)
    (hc : c ≠ ⊤) (hd : 0 ≤ d) :
    ∃ F : ℕ → Finset T, (∀ n, (↑(F n) : Set T) ⊆ A) ∧
      (∀ n t, t ∈ A → ∃ s ∈ F n, edist t s ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ n, ((F n).card : ℝ≥0∞) ≤ (c+1) * ((2 : ℝ≥0∞)^d)^n) := by
  classical
  have h (n : ℕ) := finite_net_bound hA hc hd ((1/2 : ℝ≥0)^n)
    (pow_pos (by norm_num : (0 : ℝ≥0) < 1/2) n)
    (pow_le_one₀ (by norm_num : (0 : ℝ≥0) ≤ 1/2) (by norm_num : (1/2 : ℝ≥0) ≤ 1))
  choose F hsub hcover hbound using h
  refine ⟨F, hsub, hcover, ?_⟩
  intro n
  have he : (((((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞))⁻¹)^d = ((2 : ℝ≥0∞)^d)^n := by
    rw [ENNReal.coe_pow, ENNReal.inv_pow]
    norm_num only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0),
      ENNReal.coe_one, ENNReal.coe_ofNat, one_div, inv_inv]
    rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]
  simpa only [he] using hbound n

end BCCK.MetricKolmogorovNets
