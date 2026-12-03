module
public import BCCK.MetricKolmogorovEdges
public import BCCK.MetricKolmogorovNets

/-! # Summable dyadic edge probabilities

Actual same-level and adjacent-level finite edges have squared-net cardinal
growth. Their moment tails are geometrically summable when `2*d+γ*p<q`.
The factor `2*d` is a deliberate loss; this module does not claim the sharp
fixed-moment covering threshold or a completed modification theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.MetricKolmogorovDyadic
variable {T Ω E : Type*} [PseudoEMetricSpace T] [MeasurableSpace Ω]
  [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0}

def closeEdges (F G : Finset T) (r : ℝ≥0) : Finset (T × T) := by
  classical
  exact (F.product G).filter (fun e ↦ edist e.1 e.2 ≤ r)

def edges (F : ℕ → Finset T) (n : ℕ) : Finset (T × T) := by
  classical
  exact closeEdges (F n) (F n) (3*(1/2 : ℝ≥0)^n) ∪
    closeEdges (F n) (F (n+1)) (3*(1/2 : ℝ≥0)^n)

theorem edges_dist (F : ℕ → Finset T) (n : ℕ) (e : T × T) (he : e ∈ edges F n) :
    edist e.1 e.2 ≤ (3*(1/2 : ℝ≥0)^n : ℝ≥0) := by
  classical
  rcases Finset.mem_union.mp he with h | h <;> exact (Finset.mem_filter.mp h).2

theorem edges_card (F : ℕ → Finset T) (n : ℕ) :
    (edges F n).card ≤ (F n).card*(F n).card + (F n).card*(F (n+1)).card := by
  classical
  exact (Finset.card_union_le _ _).trans (add_le_add
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _))
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)))

theorem edges_card_bound (F : ℕ → Finset T) (C b : ℝ≥0∞)
    (hF : ∀ n, ((F n).card : ℝ≥0∞) ≤ C*b^n) (n : ℕ) :
    ((edges F n).card : ℝ≥0∞) ≤ C^2*(1+b)*(b^2)^n := by
  calc
    _ ≤ ((F n).card : ℝ≥0∞)*(F n).card + ((F n).card : ℝ≥0∞)*(F (n+1)).card := by
      exact_mod_cast edges_card F n
    _ ≤ (C*b^n)*(C*b^n) + (C*b^n)*(C*b^(n+1)) := by gcongr <;> apply hF
    _ = _ := by rw [pow_succ, ← pow_mul, Nat.mul_comm 2 n, pow_mul]; ring

theorem ae_eventually_of_geometric (hX : IsKolmogorovProcess X P p q M)
    (F : ℕ → Finset (T × T)) (r δ : ℕ → ℝ≥0) (hδ : ∀ n, 0 < δ n)
    (he : ∀ n e, e ∈ F n → edist e.1 e.2 ≤ r n)
    (C a : ℝ≥0∞) (hC : C ≠ ⊤) (ha : a < 1)
    (hb : ∀ n, (F n).card*((M : ℝ≥0∞)*(r n : ℝ≥0∞)^q/(δ n : ℝ≥0∞)^p) ≤ C*a^n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ e ∈ F n,
      edist (X e.1 ω) (X e.2 ω) < (δ n : ℝ≥0∞) := by
  apply MetricKolmogorovEdges.ae_eventually_edges hX F r δ hδ he
  apply ne_top_of_le_ne_top _ (tsum_le_tsum hb)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ha).ne')

theorem dyadic_rate (d γ p q : ℝ) :
    (((2 : ℝ≥0∞)^d)^2) * (((1/2 : ℝ≥0∞))^q) /
      (((1/2 : ℝ≥0∞))^(γ*p)) = (2 : ℝ≥0∞)^(2*d+γ*p-q) := by
  have hh : (1/2 : ℝ≥0∞) = (2 : ℝ≥0∞)^(-1 : ℝ) := by
    rw [ENNReal.rpow_neg_one, one_div]
  rw [← ENNReal.rpow_mul_natCast, hh, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
    ← ENNReal.rpow_sub _ _ (by norm_num) (by norm_num)]
  congr 1
  push_cast
  ring

theorem dyadic_moment_weight (d γ : ℝ) (hγ : 0 ≤ γ) (hq : 0 ≤ q) (n : ℕ) :
    ((((2 : ℝ≥0∞)^d)^2)^n) * ((M : ℝ≥0∞) *
      ((3*(1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞)^q /
      (((((1/2 : ℝ≥0)^γ)^n : ℝ≥0) : ℝ≥0∞)^p)) =
    ((M : ℝ≥0∞)*(3 : ℝ≥0∞)^q) * ((2 : ℝ≥0∞)^(2*d+γ*p-q))^n := by
  have hc : ∀ (x : ℝ≥0∞) (a : ℝ), (x^n)^a = (x^a)^n := by
    intro x a
    rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    ENNReal.coe_rpow_of_nonneg _ hγ]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, hc, hc, ← ENNReal.rpow_mul]
  have he : (((2 : ℝ≥0∞)^d)^2)^n * ((M : ℝ≥0∞) *
      (3 : ℝ≥0∞)^q * ((1/2 : ℝ≥0∞)^q)^n / ((1/2 : ℝ≥0∞)^(γ*p))^n) =
      ((M : ℝ≥0∞)*(3 : ℝ≥0∞)^q) *
        ((((2 : ℝ≥0∞)^d)^2) * (1/2 : ℝ≥0∞)^q / (1/2 : ℝ≥0∞)^(γ*p))^n := by
    simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
    ring
  simpa only [one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ENNReal.coe_ofNat, mul_assoc] using he.trans (by rw [dyadic_rate]; ring)

theorem ae_eventually_dyadic (hX : IsKolmogorovProcess X P p q M)
    (F : ℕ → Finset T) (C : ℝ≥0∞) (hC : C ≠ ⊤) (d γ : ℝ) (hγ : 0 < γ)
    (hgap : 2*d+γ*p < q)
    (hF : ∀ n, ((F n).card : ℝ≥0∞) ≤ C*((2 : ℝ≥0∞)^d)^n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ e ∈ edges F n,
      edist (X e.1 ω) (X e.2 ω) < (((((1/2 : ℝ≥0)^γ)^n : ℝ≥0)) : ℝ≥0∞) := by
  let r (n : ℕ) := 3*(1/2 : ℝ≥0)^n
  let δ (n : ℕ) := ((1/2 : ℝ≥0)^γ)^n
  let a : ℝ≥0∞ := 2^(2*d+γ*p-q)
  let K : ℝ≥0∞ := C^2*(1+2^d)*(M : ℝ≥0∞)*3^q
  have hδ (n : ℕ) : 0 < δ n :=
    pow_pos (NNReal.rpow_pos (by norm_num : (0 : ℝ≥0) < 1/2)) n
  have hK : K ≠ ⊤ := by dsimp [K]; finiteness
  have ha : a < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  apply ae_eventually_of_geometric hX (edges F) r δ hδ (edges_dist F) K a hK ha
  intro n
  calc
    _ ≤ (C^2*(1+(2 : ℝ≥0∞)^d)*(((2 : ℝ≥0∞)^d)^2)^n) *
        ((M : ℝ≥0∞)*(r n : ℝ≥0∞)^q/(δ n : ℝ≥0∞)^p) :=
      mul_le_mul_left (edges_card_bound F C (2^d) hF n) _
    _ = _ := by
      rw [mul_assoc, dyadic_moment_weight d γ hγ.le hX.q_pos.le n]
      dsimp only [K,a]
      ring

end BCCK.MetricKolmogorovDyadic
