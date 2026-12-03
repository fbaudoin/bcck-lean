module
public import BCCK.GasketHeatBoundedGeneratorProfile
public import BCCK.GasketCellSharpOscillation
public import BCCK.GasketCellOscillationGlobal
public import BCCK.GasketSharpScale

/-! # Sharp gasket heat oscillation for bounded, square-integrable original observables -/

@[expose] public section
open MeasureTheory
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketSharpL2Heat
open GasketDilationSpace GasketNormalizedMeasure GasketIntrinsicMetric
open GasketLocalResistance GasketDimensions GasketCellFormLimit

local notation "ρ" => resistanceExponent
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel

theorem exists_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ (f : Space → ℝ), Measurable f → MemLp f 2 μ →
      ∀ B : ℝ, (∀ z, |f z| ≤ B) → ∀ x y : Space,
        |(∫ z,p t x z*f z ∂μ)-(∫ z,p t y z*f z ∂μ)| ≤
          C*(distance x y)^ρ*t^(-(ρ/walk))*B := by
  obtain ⟨K,hK,hprof⟩ := GasketHeatBoundedGeneratorProfile.exists_profile
  obtain ⟨A,hA,hcell⟩ := GasketCellSharpOscillation.bound_on_cells
  obtain ⟨M,hM,hglob⟩ := GasketCellOscillationGlobal.bound
  let Q := M*(2:ℝ)^ρ*(2+25*A*K)
  let C := max 2 Q
  have hC : 0 < C := two_pos.trans_le (le_max_left _ _)
  refine ⟨C,hC,fun t ht f hf hf₂ B hB x y ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have ht0 : 0 ≤ t^(-(ρ/walk)) := Real.rpow_nonneg ht.le _
  by_cases hxy : x = y
  · subst y
    rw [sub_self,abs_zero,distance_self,Real.zero_rpow resistanceExponent_pos.ne',mul_zero,zero_mul,zero_mul]
  let D := distance x y
  have hD : 0 < D :=
    (dist_pos.mpr hxy).trans_le (euclidean_le x y)
  by_cases hnear : D ≤ t^(1/walk)
  · obtain ⟨m,k,hD2,h5,hq⟩ := GasketSharpScale.scales t D ht hD hnear
    obtain ⟨u,g,hu,huf,hgb,hweak⟩ := hprof t ht f hf hf₂ B hB
    let ε := (3/5:ℝ)^k*(2*B+5*A*(5:ℝ)^(m+(k:ℤ))*((K/t)*B))
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    have h := hglob m (profile u) (profile u).continuous ε hε
      (fun n w z z' ↦ hcell m k n w u g B ((K/t)*B) (by positivity) huf hgb hweak z z') x y hD2
    rw [hu x,hu y] at h
    have h5K : (5:ℝ)^(m+(k:ℤ))*(K/t) ≤ 5*K := by
      have h := mul_le_mul_of_nonneg_right h5 (div_nonneg hK.le ht.le)
      rw [mul_assoc, mul_div_cancel₀ K ht.ne'] at h
      exact h
    have hterm : 2*B+5*A*(5:ℝ)^(m+(k:ℤ))*((K/t)*B) ≤ (2+25*A*K)*B := by
      have h := mul_le_mul_of_nonneg_right h5K (mul_nonneg (by positivity : 0 ≤ 5*A) hB0)
      nlinarith only [h]
    have hε' : ε ≤ (2:ℝ)^ρ * D^ρ * t^(-(ρ/walk)) * ((2+25*A*K)*B) := by
      unfold ε
      exact (mul_le_mul_of_nonneg_left hterm (by positivity)).trans
        (mul_le_mul_of_nonneg_right hq (by positivity))
    apply h.trans ((mul_le_mul_of_nonneg_left hε' hM.le).trans ?_)
    calc
      _ = Q*D^ρ*t^(-(ρ/walk))*B := by unfold Q; ring
      _ ≤ C*D^ρ*t^(-(ρ/walk))*B := by
        gcongr
        exact le_max_right _ _
  · have hs : 0 < t^(1/walk) := Real.rpow_pos_of_pos ht _
    have hpow : (t^(1/walk))^ρ = t^(ρ/walk) := by
      rw [← Real.rpow_mul ht.le]
      congr 1
      ring
    have hd' : t^(ρ/walk) ≤ D^ρ := by
      rw [← hpow]
      exact Real.rpow_le_rpow hs.le (le_of_lt (lt_of_not_ge hnear)) resistanceExponent_pos.le
    have h1 : 1 ≤ D^ρ*t^(-(ρ/walk)) := by
      rw [Real.rpow_neg ht.le,← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos ht _)).mpr hd'
    have hx := GasketHeatBoundedGeneratorProfile.heat_bounded t ht f B hB x
    have hy := GasketHeatBoundedGeneratorProfile.heat_bounded t ht f B hB y
    have he := (abs_sub _ _).trans (add_le_add hx hy)
    apply he.trans
    calc
      B+B = 2*B := by ring
      _ ≤ C*B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB0
      _ ≤ C*D^ρ*t^(-(ρ/walk))*B := by
        have h := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le hB0)
        nlinarith only [h]

end BCCK.GasketSharpL2Heat
