module
public import BCCK.BackwardCylinder
public import BCCK.OscillationHolder

/-! Actual cylinder contraction implies a spatial power modulus, with structural constants. -/
@[expose] public section
open Set
noncomputable section
namespace BCCK.CylinderHolder
variable {X : Type*} [MetricSpace X]

/-- The exponent and modulus constant precede all profiles, terminal times and radii. -/
theorem near (δ ρ dw : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hdw : 0 ≤ dw) :
    ∃ κ C : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < C ∧
      ∀ (t : ℝ) (z : X) (u : ℝ × X → ℝ), ∀ L ≥ 0,
        (∀ q, 0 ≤ u q ∧ u q ≤ L) →
        (∀ S > 0, S^dw ≤ t/2 → BackwardCylinder.oscillation u dw t z (δ*S) ≤
          ρ * BackwardCylinder.oscillation u dw t z S) →
        ∀ R > 0, R^dw ≤ t/2 → ∀ d > 0, d ≤ R → ∀ y, dist y z ≤ d →
          |u (t,z) - u (t,y)| ≤ C*L*(d/R)^κ := by
  obtain ⟨κ,C,hκ,hκ1,hC,hmod⟩ := OscillationHolder.exists_modulus δ ρ hδ hδ1 hρ hρ1
  refine ⟨κ,C,hκ,hκ1,hC,?_⟩
  intro t z u L hL hub hcontract R hR hRt d hd hdR y hy
  let ω := BackwardCylinder.oscillation u dw t z
  have hmono : Monotone ω := BackwardCylinder.monotone_oscillation u 0 L hub dw t z hdw
  have hinit : ω R ≤ L := by simpa only [sub_zero] using
    BackwardCylinder.oscillation_le u 0 L hub dw t z R
  have hscale (n : ℕ) : ω (δ^(n+1)*R) ≤ ρ*ω (δ^n*R) := by
    have hS : 0 < δ^n*R := mul_pos (pow_pos hδ _) hR
    have hSR : δ^n*R ≤ R := by
      have hp : δ^n ≤ 1 := pow_le_one₀ hδ.le hδ1.le
      nlinarith
    have hSt := (Real.rpow_le_rpow hS.le hSR hdw).trans hRt
    have hh := hcontract (δ^n*R) hS hSt
    have he : δ*(δ^n*R) = δ^(n+1)*R := by rw [pow_succ]; ring
    rwa [he] at hh
  have hh := hmod ω hmono R hR L hL hinit hscale d hd hdR
  exact (BackwardCylinder.terminal_pair u 0 L hub dw t z y d hd.le hy).trans hh

/-- The original power time scale has the exact spatial Hölder normalization. -/
theorem power_normalization (t d κ dw : ℝ) (ht : 0 < t) (hd : 0 ≤ d) :
    (d / (t/2)^(1/dw))^κ = 2^(κ/dw)*d^κ*t^(-κ/dw) := by
  have ht2 : 0 < t/2 := half_pos ht
  have hR : 0 < (t/2)^(1/dw) := Real.rpow_pos_of_pos ht2 _
  have he : ((t/2)^(1/dw))^κ = (t/2)^(κ/dw) := by
    rw [← Real.rpow_mul ht2.le]
    congr 1
    ring
  rw [Real.div_rpow hd hR.le, he, div_eq_mul_inv, ← Real.rpow_neg ht2.le,
    Real.div_rpow ht.le (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have he2 : -(κ/dw) = -κ/dw := by ring
  rw [he2]
  ring_nf

/-- Near-point cylinder iteration and the ordinary far-point range bound yield the
literal original spatial/time normalization on the whole space. -/
theorem global (δ ρ dw : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hdw : 0 < dw) :
    ∃ κ A : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < A ∧
      ∀ t > 0, ∀ (z : X) (u : ℝ × X → ℝ), ∀ L ≥ 0,
        (∀ q, 0 ≤ u q ∧ u q ≤ L) →
        (∀ S > 0, S^dw ≤ t/2 → BackwardCylinder.oscillation u dw t z (δ*S) ≤
          ρ * BackwardCylinder.oscillation u dw t z S) →
        ∀ y, |u (t,z) - u (t,y)| ≤ A * dist y z^κ * t^(-κ/dw) * L := by
  obtain ⟨κ,C,hκ,hκ1,hC,hnear⟩ := near (X := X) δ ρ dw hδ hδ1 hρ hρ1 hdw.le
  let K := max C 1
  let A := K * 2^(κ/dw)
  have hK : 1 ≤ K := le_max_right _ _
  have hA : 0 < A := mul_pos (zero_lt_one.trans_le hK) (Real.rpow_pos_of_pos two_pos _)
  refine ⟨κ,A,hκ,hκ1,hA,?_⟩
  intro t ht z u L hL hub hcontract y
  let R := (t/2)^(1/dw)
  have hR : 0 < R := Real.rpow_pos_of_pos (half_pos ht) _
  have hRt : R^dw = t/2 := by
    dsimp only [R]
    rw [one_div, Real.rpow_inv_rpow (half_pos ht).le hdw.ne']
  by_cases hzero : dist y z = 0
  · have he : y = z := dist_eq_zero.mp hzero
    subst y
    simp only [sub_self, abs_zero, dist_self, Real.zero_rpow hκ.ne', mul_zero, zero_mul, le_refl]
  have hd : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
  have hscaled : |u (t,z) - u (t,y)| ≤ K*L*(dist y z/R)^κ := by
    by_cases hnearby : dist y z ≤ R
    · have hh := hnear t z u L hL hub hcontract R hR hRt.le
        (dist y z) hd hnearby y le_rfl
      apply hh.trans
      have hx := mul_le_mul_of_nonneg_right (le_max_left C 1)
        (mul_nonneg hL
          (Real.rpow_nonneg (div_nonneg (show (0:ℝ) ≤ dist y z from dist_nonneg) hR.le) κ))
      convert hx using 1 <;> ring
    · have hAbs : |u (t,z) - u (t,y)| ≤ L := by
        rw [abs_le]
        constructor <;> linarith [(hub (t,z)).1, (hub (t,z)).2,
          (hub (t,y)).1, (hub (t,y)).2]
      have hratio : 1 ≤ dist y z/R := (one_le_div hR).mpr (lt_of_not_ge hnearby).le
      have hp : 1 ≤ (dist y z/R)^κ := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hratio hκ.le
      have hKL : L ≤ K*L := by nlinarith
      apply hAbs.trans (hKL.trans ?_)
      have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg (zero_le_one.trans hK) hL)
      simpa only [mul_one] using hh
  have hpower := power_normalization t (dist y z) κ dw ht dist_nonneg
  change (dist y z/R)^κ = _ at hpower
  rw [hpower] at hscaled
  convert hscaled using 1; dsimp only [A]; ring

end BCCK.CylinderHolder
