module
public import BCCK.GasketHeatKernelChaining
public import BCCK.GasketGeodesicPartition
public import BCCK.GasketChainingScale

/-! # The full source sub-Gaussian lower bound for the associated gasket heat kernel -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatSubGaussianLower
open GasketDilationSpace GasketDimensions GasketHeatKernel GasketHeatEvaluation
open GasketIntrinsicMetric GasketNormalizedMeasure
open GasketHeatKernelChaining GasketHeatDiagonalScaling GasketGeodesicPartition
open GasketChainingScale

local notation "μ" => normalized
local notation "B" => GasketBallVolume.ball
local notation "a" => (hausdorff / walk)

variable (S : Semigroup)

/-- Quantitative equal-step chaining gives the exact off-diagonal lower estimate. -/
theorem subgaussian_lower :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x y : Space,
      c * t^(-a) * Real.exp (-C*((distance x y)^walk/t)^(1/(walk-1))) ≤
        kernel S t x y := by
  obtain ⟨l,η,hl,hη,hnear⟩ := near_diagonal_lower S
  obtain ⟨b,Cvol,hb,hCvol,hvol⟩ := GasketBallVolume.ahlfors
  let v := b*(η/4)^hausdorff
  have hv : 0 < v := mul_pos hb (Real.rpow_pos_of_pos (by positivity) _)
  let β := min (1/2:ℝ) (l*v)
  have hβ : 0 < β := lt_min (by norm_num) (mul_pos hl hv)
  have hβ1 : β < 1 := lt_of_le_of_lt (min_le_left (1/2:ℝ) (l*v)) (by norm_num)
  let κ := -Real.log β
  have hκ : 0 < κ := neg_pos.mpr (Real.log_neg hβ hβ1)
  let D := (2/η)^(walk/(walk-1))
  have hD : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨l*Real.exp (-κ),κ*D,mul_pos hl (Real.exp_pos _),mul_pos hκ hD,fun t ht x y ↦ ?_⟩
  let d := distance x y
  have hd : 0 ≤ d := dist_nonneg.trans (euclidean_le x y)
  let Q := (2*d/(η*t^(1/walk)))^(walk/(walk-1))
  have hQ : 0 ≤ Q := Real.rpow_nonneg (by positivity) _
  let n := ⌈Q⌉₊
  let N := n+1
  have hN : 0 < N := Nat.succ_pos _
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  let τ := t/(N:ℝ)
  have hτ : 0 < τ := div_pos ht hN'
  have hτle : τ ≤ t := div_le_self ht.le hN1
  have hQn : Q ≤ (n:ℝ) := Nat.le_ceil Q
  have hQn' : (n:ℝ) ≤ Q+1 := (Nat.ceil_lt_add_one hQ).le
  have hQN : Q ≤ (N:ℝ) := hQn.trans (by exact_mod_cast Nat.le_succ n)
  have hstep0 : d/(N:ℝ) ≤ η/2*τ^(1/walk) := step_of_length d t η hd ht hη N hN hQN
  let z := chain x y N hN
  have hstep (i : ℕ) (hi : i ≤ n) : distance (z i) (z (i+1)) ≤ η/2*τ^(1/walk) := by
    change distance (chain x y N hN i) (chain x y N hN (i+1)) ≤ _
    rw [chain_step x y N hN i (Nat.lt_succ_of_le hi)]
    exact hstep0
  have hr : 0 < η/4*τ^(1/walk) := mul_pos (by positivity) (Real.rpow_pos_of_pos hτ _)
  have hx : x ∈ B (z 0) (η/4*τ^(1/walk)) := by
    change distance x (chain x y N hN 0) < _
    rwa [chain_zero,distance_self]
  have hy : y ∈ B (z (n+1)) (η/4*τ^(1/walk)) := by
    change distance y (chain x y N hN N) < _
    rwa [chain_last,distance_self]
  have hk := chain_bound S hnear hl hη v β τ hβ.le (min_le_right _ _) hτ
    (ball_scaled_volume b (η/4) τ hb (by positivity) hτ
      (fun x r hr ↦ (hvol x r hr).1)) z n hstep x y hx hy
  have htN : ((n+1:ℕ):ℝ)*τ = t := by
    change (N:ℝ)*(t/(N:ℝ)) = t
    rw [mul_div_cancel₀ _ hN'.ne']
  rw [htN] at hk
  have hβpower : Real.exp (Real.log β*(Q+1)) ≤ β^n := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hβ]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hQn'
      (Real.log_nonpos hβ.le hβ1.le))
  have hτpower : t^(-a) ≤ τ^(-a) :=
    Real.rpow_le_rpow_of_nonpos hτ hτle (neg_nonpos.mpr heat_exponent_pos.le)
  have hQS : Q = D*(d^walk/t)^(1/(walk-1)) := distance_scale d t η hd ht hη
  calc
    l*Real.exp (-κ)*t^(-a)*Real.exp (-(κ*D)*(d^walk/t)^(1/(walk-1))) =
        l*Real.exp (Real.log β*(Q+1))*t^(-a) := by
      rw [show -(κ*D)*(d^walk/t)^(1/(walk-1)) = -κ*Q by rw [hQS]; ring]
      rw [show l*Real.exp (-κ)*t^(-a)*Real.exp (-κ*Q) =
        l*(Real.exp (-κ)*Real.exp (-κ*Q))*t^(-a) by ring, ← Real.exp_add]
      congr 2
      unfold κ
      ring_nf
    _ ≤ l*β^n*τ^(-a) := mul_le_mul (mul_le_mul_of_nonneg_left hβpower hl.le) hτpower
      (Real.rpow_nonneg ht.le _) (by positivity)
    _ ≤ _ := hk

end BCCK.GasketHeatSubGaussianLower
