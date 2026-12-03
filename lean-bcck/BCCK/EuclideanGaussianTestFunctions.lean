module
public import BCCK.EuclideanGaussianClosedForm
public import BCCK.OriginalFormNormalContraction
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Compact smooth tests and normal contractions of the Gaussian closed form -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianTestFunctions

open EuclideanGaussianHeat EuclideanGaussianClosedForm
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))

/-- Every Euclidean compactly supported C¹ function represents an actual form vector. -/
theorem exists_test (g : Xₙ → ℝ) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ u : SpaceOfForm n, (inclusion n u : Xₙ → ℝ) =ᵐ[νₙ] g := by
  let hm : MemLp g 2 νₙ := hg.continuous.memLp_of_hasCompactSupport hgc
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg one_ne_zero
  obtain ⟨u,hu⟩ := exists_of_compact_lipschitz n (hm.toLp g) g hm.coeFn_toLp L hL
    (tsupport g) hgc (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
  exact ⟨u,by rw [hu]; exact hm.coeFn_toLp⟩

/-- The actual form contains compact smooth representatives that approximate every
compact continuous function uniformly, with support inside that of the original function. -/
theorem exists_uniform_approximation (f : Xₙ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (u : SpaceOfForm n) (g : Xₙ → ℝ), (inclusion n u : Xₙ → ℝ) =ᵐ[νₙ] g ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ Function.support g ⊆ Function.support f ∧
      ∀ x, |g x - f x| < ε := by
  obtain ⟨g,hg,happ,hsupp⟩ := hf.exists_contDiff_approx ⊤
    (continuous_const : Continuous (fun _ : Xₙ ↦ ε)) (fun _ ↦ hε)
  have hgc := hfc.mono hsupp
  obtain ⟨u,hu⟩ := exists_test n g (hg.of_le (by simp)) hgc
  exact ⟨u,g,hu,hg,hgc,hsupp,fun x ↦ by simpa only [Real.dist_eq] using happ x⟩

/-- The actual Euclidean Gaussian closed form is Markovian on the whole form domain. -/
theorem normal_contraction (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0)
    (u : SpaceOfForm n) :
    ∃ v : SpaceOfForm n, (inclusion n v : Xₙ → ℝ) =ᵐ[νₙ] (φ ∘ (inclusion n u : Xₙ → ℝ)) ∧
      energy n v v ≤ energy n u u := by
  let p := EuclideanGaussianSource.sourceKernel n
  let s := EuclideanGaussianSemigroup.semigroup n
  have hk := EuclideanGaussianSource.properties n
  obtain ⟨v,hv,he⟩ := OriginalFormNormalContraction.normal_contraction νₙ p
    (continuousOn_sourceKernel n) hk.nonneg hk.mass (fun t _ x y ↦ hk.symmetric t x y)
    ((n:ℝ)/2) (EuclideanGaussianSemigroup.upperConstant n)
    (EuclideanGaussianSemigroup.uniform_upper n) s φ hφ hφ0 u
  change inclusion n v = _ at hv
  refine ⟨v,?_,he⟩
  rw [hv]
  exact DominatedKernelNormalContraction.normalMap_ae νₙ φ hφ hφ0 (inclusion n u)

end BCCK.EuclideanGaussianTestFunctions
