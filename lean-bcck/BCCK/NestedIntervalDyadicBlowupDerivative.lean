module

public import BCCK.NestedIntervalDyadicPrimitive
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The pointwise dyadic blowup domain has a global positive-half \(L^2\) derivative -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.NestedIntervalDyadicEnergy

local notation "ν" => (volume : Measure ℝ)
local notation "R" n:arg => ((2:ℝ)^n)
local notation "I" n:arg => Ioc (0:ℝ) (R n)

private theorem exists_local_deriv (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    {r B : ℝ} (hr : 0 < r) (hB : ∀ n, graphEnergy r f n ≤ B) :
    IntegrableOn (fun x ↦ (deriv f x)^2) (Ioc 0 r) ν ∧
      (∀ x ∈ Icc 0 r, f x = f 0 + ∫ t in 0..x, deriv f t) ∧
      Tendsto (graphEnergy r f) atTop (𝓝 (∫ x in Ioc 0 r, (deriv f x)^2)) := by
  obtain ⟨g, _, hp, hd, hlim⟩ :=
    exists_L2_derivative_of_bdd_graphEnergy hr f (hf.mono fun _ hx ↦ hx.1)
      ⟨B, by rintro y ⟨n, hn⟩; rw [← hn]; exact hB n⟩
  rw [restrict_Ioo_eq_restrict_Ioc] at hd
  have hEq : deriv f =ᵐ[(ν).restrict (Ioc 0 r)] g := hd.mono fun x hx ↦ hx.deriv
  have hsq : (fun x ↦ (deriv f x)^2) =ᵐ[(ν).restrict (Ioc 0 r)] fun x ↦ (g x)^2 :=
    hEq.mono fun x hx ↦ congrArg (·^2) hx
  refine ⟨(Lp.memLp g).integrable_sq.integrableOn.congr hsq.symm, ?_, ?_⟩
  · intro x hx
    have hs : Ioc 0 x ⊆ Ioc 0 r := Ioc_subset_Ioc_right hx.2
    rw [hp x hx, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    exact congrArg (f 0 + ·)
      (integral_congr_ae (hEq.filter_mono (ae_mono (Measure.restrict_mono_set ν hs)))).symm
  · rw [integral_congr_ae hsq]
    exact hlim

/-- A single bound on all refinement levels and exhaustion intervals makes
the actual derivative globally square-integrable on the positive half-line. -/
theorem blowup_deriv_memLp (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    (B : ℝ) (hB : ∀ m n : ℕ, graphEnergy (R m) f n ≤ B) :
    MemLp (deriv f) 2 ((ν).restrict (Ioi 0)) ∧
      (∀ x ≥ 0, f x = f 0 + ∫ r in 0..x, deriv f r) ∧
      (∀ m : ℕ, Tendsto (graphEnergy (R m) f) atTop
        (𝓝 (∫ r in I m, (deriv f r)^2))) ∧
      Tendsto (fun m : ℕ ↦ ∫ r in I m, (deriv f r)^2) atTop
        (𝓝 (∫ r in Ioi 0, (deriv f r)^2)) := by
  have hLoc (m : ℕ) := exists_local_deriv f hf (show 0 < R m by positivity) (hB m)
  have hD : Directed (· ⊆ ·) (fun m : ℕ ↦ I m) :=
    (show Monotone (fun m : ℕ ↦ I m) from
      fun _ _ h ↦ Ioc_subset_Ioc_right (pow_le_pow_right₀ (by norm_num) h)).directed_le
  have hUnion : (⋃ m : ℕ, I m) = Ioi 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      exact hm.1
    · intro hx
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
      exact mem_iUnion.mpr ⟨m, hx, hm.le⟩
  have hbe (m : ℕ) : (∫ r in I m, (deriv f r)^2) ≤ B :=
    le_of_tendsto (hLoc m).2.2 (Eventually.of_forall (hB m))
  have hi : IntegrableOn (fun r ↦ (deriv f r)^2) (Ioi 0) ν := by
    refine ⟨((measurable_deriv f).pow_const 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ r in Ioi (0:ℝ), ‖(deriv f r)^2‖ₑ) < ∞
    have hh (r : ℝ) : |(deriv f r)^2| = (deriv f r)^2 := abs_of_nonneg (sq_nonneg _)
    simp_rw [Real.enorm_eq_ofReal_abs, hh]
    rw [← hUnion, setLIntegral_iUnion_of_directed _ hD]
    refine (show _ ≤ ENNReal.ofReal B from iSup_le fun m ↦ ?_).trans_lt ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal (hLoc m).1
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbe m)
  refine ⟨(memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).2 hi, ?_,
    fun m ↦ (hLoc m).2.2, ?_⟩
  · intro x hx
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
    exact (hLoc m).2.1 x ⟨hx, hm.le⟩
  · have hh := intervalIntegral_tendsto_integral_Ioi 0 hi
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    convert hh using 1
    funext m
    exact (intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ R m)).symm

end BCCK.NestedIntervalDyadicEnergy
