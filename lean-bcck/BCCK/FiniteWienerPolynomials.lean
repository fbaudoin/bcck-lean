module

public import BCCK.WienerChaosGradient
public import BCCK.SourceWienerExpansion
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # Actual finite original Gaussian polynomials and their well-defined gradient

The finite coefficient-to-random-variable map is proved injective by the
original factorial energy identity. Its gradient therefore defines an actual
linear partial operator on the original noise-generated L² subspace.
-/

@[expose] public section
open MeasureTheory
open scoped DirectSum Topology
noncomputable section
namespace BCCK.FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The ORIGINAL all-W-measurable scalar L² subspace, on unchanged Ω/P. -/
abbrev NoiseL2 := lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P

/-- Finite dependent-support families of original symmetric kernels, including scalar degree zero. -/
abbrev Coefficients (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  ⨁ n : ℕ, HilbertWienerTransport.Kernel H n

/-- Each original chaos integral is an actual original-noise L² class. -/
def gradeIntegral (n : ℕ) : HilbertWienerTransport.Kernel H n →L[ℝ] NoiseL2 D :=
  (HilbertWienerTransport.integral D basis n).codRestrict _ (fun f ↦
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (SourceWienerExpansion.aestronglyMeasurable_integral D basis n f))

/-- The actual finite Gaussian polynomial in original noise-generated L². -/
def integral : Coefficients H →ₗ[ℝ] NoiseL2 D :=
  DirectSum.toModule ℝ ℕ (NoiseL2 D) (fun n ↦ (gradeIntegral D basis n).toLinearMap)

set_option backward.isDefEq.respectTransparency false in
/-- A one-degree polynomial is exactly its original chaos integral, with no normalization change. -/
theorem integral_lof (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    integral D basis (DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) n f) =
      gradeIntegral D basis n f :=
  DirectSum.toModule_lof (φ := fun j ↦ (gradeIntegral D basis j).toLinearMap) ℝ n f

set_option backward.isDefEq.respectTransparency false in
/-- The finite family has its actual convergent all-order expansion in original noise L². -/
theorem hasSum_integral (a : Coefficients H) :
    HasSum (fun n ↦ gradeIntegral D basis n (a n)) (integral D basis a) := by
  classical
  have hs : HasSum (fun n ↦ gradeIntegral D basis n (a n))
      (∑ n ∈ a.support, gradeIntegral D basis n (a n)) :=
    hasSum_sum_of_ne_finset_zero (s := a.support)
    (f := fun n ↦ gradeIntegral D basis n (a n)) (fun n hn ↦ by
      rw [DFinsupp.notMem_support_iff.mp hn, map_zero])
  simpa only [integral, DirectSum.toModule, DFinsupp.lsum, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    DFinsupp.sumAddHom_apply, DFinsupp.sum, LinearMap.toAddMonoidHom_coe,
    ContinuousLinearMap.coe_coe] using hs

/-- Zero original polynomial has no hidden nonzero kernel at any finite degree. -/
theorem eq_zero_of_integral_eq_zero (a : Coefficients H) (ha : integral D basis a = 0) : a = 0 := by
  have hs := (hasSum_integral D basis a).map
    (lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P).subtypeL
    (lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P).subtypeL.continuous
  have he := HilbertWienerTransport.hasSum_energy D basis (fun n ↦ a n)
    (integral D basis a).val hs
  apply DFinsupp.ext
  intro n
  have ht := he.summable.le_tsum n (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [he.tsum_eq, ha, Submodule.coe_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at ht
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn : ‖a n‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a n‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

/-- Distinct finite original Gaussian kernel families give distinct original random variables. -/
theorem integral_injective : Function.Injective (integral D basis) := by
  intro a b hab
  have he : integral D basis (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_integral_eq_zero D basis (a - b) he)

/-- The finite original Gaussian polynomials are dense in the actual original all-W L². -/
theorem dense_range_integral : Dense (↑(LinearMap.range (integral D basis)) : Set (NoiseL2 D)) := by
  let : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
    ⟨GivenNoiseSigma.sourceSigma_le D⟩
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro F hF
  have ho := (Submodule.mem_orthogonal (LinearMap.range (integral D basis)) F).mp hF
  obtain ⟨f, hf, _⟩ := SourceWienerExpansion.existsUnique_expansion D basis F.val
    (mem_lpMeas_iff_aestronglyMeasurable.mp F.property)
  have hz (n : ℕ) : inner ℝ F.val (HilbertWienerTransport.integral D basis n (f n)) = 0 := by
    rw [real_inner_comm]
    have hm : gradeIntegral D basis n (f n) ∈ LinearMap.range (integral D basis) :=
      ⟨DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) n (f n),
        integral_lof D basis n (f n)⟩
    exact ho (gradeIntegral D basis n (f n)) hm
  have hs := hf.map (innerSL ℝ F.val) (innerSL ℝ F.val).continuous
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (inner ℝ F.val F.val) := by
    change HasSum (fun n ↦ inner ℝ F.val (HilbertWienerTransport.integral D basis n (f n)))
      (inner ℝ F.val F.val) at hs
    simpa only [hz] using hs
  apply Subtype.ext
  exact inner_self_eq_zero.mp (hzero.unique hasSum_zero)

/-- Finite gradient at scalar degree zero is zero; positive degrees use their actual graded map. -/
def gradeGradient : (n : ℕ) → HilbertWienerTransport.Kernel H n →L[ℝ] Lp (TemporalNoise.Space H) 2 P
  | 0 => 0
  | n + 1 => WienerChaosGradient.component D basis n

/-- Actual finite gradient sum on the original finite symmetric coefficient families. -/
def gradient : Coefficients H →ₗ[ℝ] Lp (TemporalNoise.Space H) 2 P :=
  DirectSum.toModule ℝ ℕ (Lp (TemporalNoise.Space H) 2 P)
    (fun n ↦ (gradeGradient D basis n).toLinearMap)

/-- The well-defined original finite Gaussian gradient, as a genuine partial linear operator. -/
def derivative : NoiseL2 D →ₗ.[ℝ] Lp (TemporalNoise.Space H) 2 P where
  domain := LinearMap.range (integral D basis)
  toFun := (gradient D basis).comp
    (LinearEquiv.ofInjective (integral D basis) (integral_injective D basis)).symm.toLinearMap

/-- The induced finite gradient retains the actual given finite coefficient sum. -/
theorem derivative_integral (a : Coefficients H) :
    derivative D basis ⟨integral D basis a, ⟨a, rfl⟩⟩ = gradient D basis a := by
  change gradient D basis ((LinearEquiv.ofInjective (integral D basis)
    (integral_injective D basis)).symm
      ((LinearEquiv.ofInjective (integral D basis) (integral_injective D basis)) a)) = _
  rw [LinearEquiv.symm_apply_apply]

end BCCK.FiniteWienerPolynomials
