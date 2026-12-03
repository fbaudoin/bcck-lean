module

public import BCCK.FlatWhitePower
public import PAM.WickPolynomial
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Even and odd halves of the half-power white energy series -/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace BCCK.HalfPowerEnergySeries

open FlatWhitePower

private def parity : ℕ ⊕ ℕ ≃ ℕ :=
  Equiv.ofBijective (Sum.elim (fun n ↦ 2*n) (fun n ↦ 2*n+1)) (by
    constructor
    · intro x y h
      cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> omega
    · intro n
      by_cases hn : n % 2 = 0
      · exact ⟨Sum.inl (n/2), by change 2*(n/2) = n; omega⟩
      · exact ⟨Sum.inr (n/2), by change 2*(n/2)+1 = n; omega⟩)

private theorem gamma_ge (n : ℕ) :
    Real.Gamma (3/2) * (n.factorial : ℝ) ≤ Real.Gamma ((n:ℝ)+3/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Real.Gamma_pos_of_pos (show (0:ℝ) < 3/2 by norm_num)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      show (n:ℝ)+1+3/2 = ((n:ℝ)+3/2)+1 by ring,
      Real.Gamma_add_one (by positivity : (n:ℝ)+3/2 ≠ 0)]
    calc
      _ = ((n:ℝ)+1) * (Real.Gamma (3/2) * n.factorial) := by ring
      _ ≤ ((n:ℝ)+3/2) * (Real.Gamma (3/2) * n.factorial) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h.le (Nat.cast_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

theorem coefficient_even (z t : ℝ) (n : ℕ) :
    coefficient (1/2) z (2*n) t = (z^2*t)^n / n.factorial := by
  have he : ((2*n:ℕ):ℝ) * (1/2) = n := by push_cast; ring
  rw [coefficient, he, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, pow_mul, mul_pow]

theorem coefficient_odd_le (z t : ℝ) (hz : 0 ≤ z) (ht : 0 < t) (n : ℕ) :
    coefficient (1/2) z (2*n+1) t ≤
      (z * t^(1/2:ℝ) / Real.Gamma (3/2)) * ((z^2*t)^n / n.factorial) := by
  have he : ((2*n+1:ℕ):ℝ) * (1/2) = (n:ℝ)+1/2 := by push_cast; ring
  have he' : (n:ℝ)+1/2+1 = (n:ℝ)+3/2 := by ring
  have hG : 0 < Real.Gamma (3/2) := Real.Gamma_pos_of_pos (by norm_num)
  have hD : 0 < Real.Gamma (3/2) * (n.factorial : ℝ) := mul_pos hG (by positivity)
  rw [coefficient, he, he', Real.rpow_add ht, Real.rpow_natCast, pow_succ, pow_mul]
  calc
    _ ≤ (z^2)^n * z * (t^n*t^(1/2:ℝ)) /
        (Real.Gamma (3/2)*(n.factorial:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hD (gamma_ge n)
    _ = _ := by rw [mul_pow]; ring

/-- The even terms give the exact exponential lower bound and the odd terms
add at most a square-root prefactor. -/
theorem bounds (z t S : ℝ) (hz : 0 ≤ z) (ht : 0 < t)
    (h : HasSum (fun n ↦ coefficient (1/2) z n t) S) :
    Real.exp (z^2*t) ≤ S ∧
      S ≤ (1 + z * t^(1/2:ℝ)/Real.Gamma (3/2)) * Real.exp (z^2*t) := by
  let f := fun n ↦ coefficient (1/2) z n t
  let c := z * t^(1/2:ℝ)/Real.Gamma (3/2)
  have hInjectO : Function.Injective (fun n : ℕ ↦ 2*n+1) := by
    intro i j hij
    change 2*i+1 = 2*j+1 at hij
    omega
  have ho : Summable (fun n ↦ f (2*n+1)) := h.summable.comp_injective hInjectO
  have heSum : HasSum (fun n ↦ f (2*n)) (Real.exp (z^2*t)) :=
    (PAM.WickPolynomial.hasSum_exp (z^2*t)).congr_fun (coefficient_even z t)
  have hparts : S = Real.exp (z^2*t) + ∑' n, f (2*n+1) := by
    have hsplit : HasSum (f ∘ parity)
        (Real.exp (z^2*t) + ∑' n, f (2*n+1)) := heSum.sum ho.hasSum
    exact (parity.hasSum_iff.mp hsplit).unique h |>.symm
  rw [hparts]
  constructor
  · exact le_add_of_nonneg_right (tsum_nonneg (fun _ ↦ coefficient_nonneg (1/2) z
      (by norm_num) hz _ t ht.le))
  · have hm := (PAM.WickPolynomial.hasSum_exp (z^2*t)).mul_left c
    have ho' := ho.tsum_le_tsum (fun n ↦ coefficient_odd_le z t hz ht n) hm.summable
    rw [hm.tsum_eq] at ho'
    dsimp only [c] at ho'
    linarith

/-- The logarithmic rate of the actual half-power second-moment series is
the square of its scalar Gamma-normalized coefficient. -/
theorem rate (z : ℝ) (hz : 0 ≤ z) (M : ℝ → ℝ)
    (h : ∀ t > 0, HasSum (fun n ↦ coefficient (1/2) z n t) (M t)) :
    Tendsto (fun t ↦ Real.log (M t)/t) atTop (𝓝 (z^2)) := by
  let L := z / Real.Gamma (3/2)
  have hL : 0 ≤ L := div_nonneg hz (Real.Gamma_pos_of_pos (by norm_num)).le
  have htop : Tendsto (fun t : ℝ ↦ z^2 + L*t^(-(1/2:ℝ))) atTop (𝓝 (z^2)) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).const_mul L).const_add (z^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hp := (bounds z t (M t) hz ht (h t ht)).1
    have hl := Real.log_le_log (Real.exp_pos _) hp
    rw [Real.log_exp] at hl
    exact (le_div_iff₀ ht).mpr hl
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨hl, hu⟩ := bounds z t (M t) hz ht (h t ht)
    let K := 1+L*t^(1/2:ℝ)
    have hK : 0 < K := add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hL (Real.rpow_nonneg ht.le _))
    have hu' : M t ≤ K*Real.exp (z^2*t) := by
      convert hu using 1
      dsimp only [K, L]
      ring
    have hlog := Real.log_le_log ((Real.exp_pos _).trans_le hl) hu'
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hR := Real.log_le_sub_one_of_pos hK
    have hPow : t^(1/2:ℝ)/t = t^(-(1/2:ℝ)) := by
      calc
        _ = t^(1/2:ℝ)/t^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub ht]; norm_num
    calc
      Real.log (M t)/t ≤ (Real.log K+z^2*t)/t :=
        div_le_div_of_nonneg_right hlog ht.le
      _ ≤ (L*t^(1/2:ℝ)+z^2*t)/t := by
        apply div_le_div_of_nonneg_right _ ht.le
        dsimp only [K] at hR
        linarith
      _ = _ := by rw [add_div, mul_div_assoc, hPow, mul_div_cancel_right₀ _ ht.ne']; ring

end BCCK.HalfPowerEnergySeries
