module
public import BCCK.EuclideanGaussianTestFunctions
public import BCCK.EuclideanGaussianGradientForm
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! # Real Schwartz functions lift continuously into the actual Gaussian form -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianSchwartzForm

open EuclideanGaussianHeat EuclideanGaussianClosedForm
open EuclideanGaussianSource EuclideanGaussianSemigroup

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "S" => 𝓢(Space n, ℝ)
local notation "T" => (semigroup n).operator
local notation "p" => sourceKernel n
local notation "s" => semigroup n
local notation "hc" => continuousOn_sourceKernel n
local notation "hn" => (properties n).nonneg
local notation "hm" => (properties n).mass
local notation "hs" => (fun t (_ : 0 < t) x y ↦ (properties n).symmetric t x y)
local notation "hu" => uniform_upper n
local notation "C" => upperConstant n
local notation "ρ" => (n : ℝ)/2
local notation "con" => OriginalHeatContraction.norm_apply_le νₙ p hc hn hm hs ρ C hu s
local notation "sym" => OriginalHeatContraction.inner_operator νₙ p hc hn hm hs ρ C hu s

/-- Physical L² derivative on the real Schwartz space. -/
abbrev l2Derivative : S →L[ℝ] Lp (Xₙ →L[ℝ] ℝ) 2 νₙ :=
  (SchwartzMap.toLpCLM ℝ (Xₙ →L[ℝ] ℝ) 2 νₙ).comp (SchwartzMap.fderivCLM ℝ Xₙ ℝ)

private theorem derivative_norm (g : S) :
    ‖l2Derivative n g‖^2 = ∫ x : Xₙ, ‖fderiv ℝ g x‖^2 ∂νₙ := by
  change ‖(SchwartzMap.fderivCLM ℝ Xₙ ℝ g).toLp 2 νₙ‖^2 = _
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, SchwartzMap.fderivCLM_apply]
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (integral_nonneg (f := fun x : Xₙ ↦ ‖fderiv ℝ g x‖^2)
    (fun _ ↦ sq_nonneg _))

/-- Every real Schwartz test satisfies the original finite-time energy bound by its
physical square-integrable first derivative. -/
theorem finiteEnergy_le (t : ℝ) (ht : 0 < t) (g : S) :
    SemigroupEnergyEstimates.finiteEnergy T t (g.toLp 2 νₙ) ≤ ‖l2Derivative n g‖^2 := by
  let B : Set S := {f | SemigroupEnergyEstimates.finiteEnergy T t (f.toLp 2 νₙ) ≤
    ‖l2Derivative n f‖^2}
  have hB : IsClosed B := by
    apply isClosed_le
    · unfold SemigroupEnergyEstimates.finiteEnergy
      fun_prop
    · fun_prop
  have hK : {f : S | HasCompactSupport (f : Xₙ → ℝ)} ⊆ B := by
    intro f hf
    obtain ⟨u,hu'⟩ := EuclideanGaussianTestFunctions.exists_test n f (f.smooth 1) hf
    have he : inclusion n u = f.toLp 2 νₙ :=
      Lp.ext (hu'.trans (f.coeFn_toLp 2 νₙ).symm)
    have henergy := EuclideanGaussianGradientForm.energy_eq_gradient n u f hu' (f.smooth 1) hf
    have hb := SemigroupClosedEnergy.finiteEnergy_le T (semigroup n).continuous con sym
      (semigroup n).comp (semigroup n).zero t ht u
    change SemigroupEnergyEstimates.finiteEnergy T t (inclusion n u) ≤ energy n u u at hb
    rw [he,henergy,← derivative_norm] at hb
    exact hb
  have hd : Dense {f : S | HasCompactSupport (f : Xₙ → ℝ)} := SchwartzMap.dense_hasCompactSupport
  have hh := closure_minimal hK hB
  rw [hd.closure_eq] at hh
  exact hh (mem_univ g)

/-- Every real Schwartz function has a unique ambient representative in the actual form. -/
theorem exists_lift (g : S) :
    ∃ u : SpaceOfForm n, inclusion n u = g.toLp 2 νₙ ∧ energy n u u ≤ ‖l2Derivative n g‖^2 :=
  SemigroupClosedEnergy.exists_of_finiteEnergy_bound T (semigroup n).continuous con sym
    (semigroup n).comp (semigroup n).zero (g.toLp 2 νₙ) (‖l2Derivative n g‖^2)
    (sq_nonneg _) (fun t ht ↦ finiteEnergy_le n t ht g)

/-- The form vector realized by the original real Schwartz function. -/
def lift (g : S) : SpaceOfForm n := (exists_lift n g).choose

theorem inclusion_lift (g : S) : inclusion n (lift n g) = g.toLp 2 νₙ :=
  (exists_lift n g).choose_spec.1

theorem energy_lift_le (g : S) : energy n (lift n g) (lift n g) ≤ ‖l2Derivative n g‖^2 :=
  (exists_lift n g).choose_spec.2

theorem injective_inclusion : Function.Injective (inclusion n) :=
  OriginalHeatEnergy.injective_inclusion νₙ p hc hn hm hs ρ C hu s

private theorem lift_sub (f g : S) : lift n (f-g) = lift n f - lift n g := by
  apply injective_inclusion
  rw [inclusion_lift,map_sub,inclusion_lift,inclusion_lift]
  exact (SchwartzMap.toLpCLM ℝ ℝ 2 νₙ).map_sub f g

private theorem norm_lift_le (g : S) :
    ‖lift n g‖^2 ≤ ‖g.toLp 2 νₙ‖^2 + ‖l2Derivative n g‖^2 := by
  rw [OriginalHeatEnergy.norm_sq]
  change ‖inclusion n (lift n g)‖^2 + energy n (lift n g) (lift n g) ≤ _
  rw [inclusion_lift]
  exact add_le_add_right (energy_lift_le n g) _

/-- Real Schwartz convergence controls the true shifted Gaussian form norm. -/
theorem continuous_lift : Continuous (lift n) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcont : Continuous (fun g : S ↦ ‖(g-f).toLp 2 νₙ‖^2 + ‖l2Derivative n (g-f)‖^2) := by
    fun_prop
  have hzero : ‖(f-f).toLp 2 νₙ‖^2 + ‖l2Derivative n (f-f)‖^2 = 0 := by
    change ‖SchwartzMap.toLpCLM ℝ ℝ 2 νₙ (f-f)‖^2 + ‖l2Derivative n (f-f)‖^2 = 0
    simp only [sub_self,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  have hsmall : ‖(f-f).toLp 2 νₙ‖^2 + ‖l2Derivative n (f-f)‖^2 < ε^2 := by
    rw [hzero]
    exact sq_pos_of_pos hε
  have hd : ∀ᶠ g : S in 𝓝 f, ‖(g-f).toLp 2 νₙ‖^2 + ‖l2Derivative n (g-f)‖^2 < ε^2 :=
    hcont.continuousAt.eventually (eventually_lt_nhds hsmall)
  filter_upwards [hd] with g hg
  rw [dist_eq_norm,← lift_sub]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((norm_lift_le n (g-f)).trans_lt hg)

/-- Every original real Schwartz form vector is in the shifted form closure of
compactly supported smooth tests. -/
theorem lift_mem_closure_compact_core (g : S) :
    lift n g ∈ closure {u : SpaceOfForm n | ∃ f : Xₙ → ℝ,
      (inclusion n u : Xₙ → ℝ) =ᵐ[νₙ] f ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f} := by
  let U := {u : SpaceOfForm n | ∃ f : Xₙ → ℝ,
      (inclusion n u : Xₙ → ℝ) =ᵐ[νₙ] f ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  have hg : g ∈ closure {f : S | HasCompactSupport (f : Xₙ → ℝ)} := by
    rw [SchwartzMap.dense_hasCompactSupport.closure_eq]
    trivial
  have hMap : MapsTo (lift n) {f : S | HasCompactSupport (f : Xₙ → ℝ)} U := by
    intro f hf
    exact ⟨f,by rw [inclusion_lift]; exact f.coeFn_toLp 2 νₙ, f.smooth ⊤, hf⟩
  exact (hMap.closure (continuous_lift n)) hg

end BCCK.EuclideanGaussianSchwartzForm
