module
public import BCCK.EuclideanCompactLipschitzEnergy
public import BCCK.OriginalHeatEnergy
public import BCCK.SemigroupFormWeakGraph

/-! # The actual closed energy form of Euclidean Gaussian heat -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped NNReal InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianClosedForm

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianSemigroup

variable (n : ℕ)
local notation "μ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n
local notation "s" => semigroup n
local notation "ρ" => (n : ℝ)/2
local notation "C" => upperConstant n

theorem continuousOn_sourceKernel :
    ContinuousOn (fun q : ℝ × (Space n × Space n) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1} :=
  (continuousOn_kernel n).congr (fun q hq ↦ PositiveTimeHeat.zeroExtend_of_pos _ hq q.2.1 q.2.2)

local notation "hc" => continuousOn_sourceKernel n
local notation "hn" => (properties n).nonneg
local notation "hm" => (properties n).mass
local notation "hs" => (fun t (_ : 0 < t) x y ↦ (properties n).symmetric t x y)
local notation "hu" => uniform_upper n
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hc hn hm hs ρ C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hc hn hm hs ρ C hu s

/-- The actual Gaussian generator-core completion in shifted energy. -/
abbrev SpaceOfForm := OriginalHeatEnergy.Space μ p hc hn hm hs ρ C hu s

/-- The actual Gaussian form inclusion into real Lebesgue L². -/
abbrev inclusion : SpaceOfForm n →L[ℝ] Lp ℝ 2 μ :=
  OriginalHeatEnergy.inclusion μ p hc hn hm hs ρ C hu s

/-- The unshifted bilinear form of Gaussian heat. -/
abbrev energy (u v : SpaceOfForm n) : ℝ := OriginalHeatEnergy.energy μ p hc hn hm hs ρ C hu s u v

/-- The weak generator of this form agrees as a full graph with the Gaussian generator. -/
theorem associated (f a : Lp ℝ 2 μ) :
    ClosedFormAssociation.WeakGraph (inclusion n) f a ↔ (f,a) ∈ (semigroup n).generator.graph :=
  (SemigroupFormWeakGraph.associated (semigroup n).operator (semigroup n).continuous con sym (semigroup n).comp (semigroup n).zero f a).trans
    ((semigroup n).graph f a)

/-- Every compactly supported Lipschitz representative belongs to the actual Gaussian form. -/
theorem exists_of_compact_lipschitz (f : Lp ℝ 2 μ) (g : EuclideanGaussianHeat.Space n → ℝ)
    (hg : (f : EuclideanGaussianHeat.Space n → ℝ) =ᵐ[μ] g)
    (L : ℝ≥0) (hL : LipschitzWith L g) (K : Set (EuclideanGaussianHeat.Space n))
    (hK : IsCompact K) (hsupp : ∀ x ∉ K, g x = 0) :
    ∃ u : SpaceOfForm n, inclusion n u = f := by
  apply (SemigroupClosedEnergy.mem_range_iff_bounded (semigroup n).operator (semigroup n).continuous con sym (semigroup n).comp (semigroup n).zero f).mpr
  refine ⟨2 * (μ).real K * (L:ℝ)^2 * ∫ z : EuclideanGaussianHeat.Space n,
    ‖z‖^2 ∂ProbabilityTheory.stdGaussian (EuclideanGaussianHeat.Space n), fun t ht ↦ ?_⟩
  have h := EuclideanCompactLipschitzEnergy.finiteEnergy_le n f g hg L hL K hK hsupp
    t.toNNReal (Real.toNNReal_pos.mpr ht)
  simpa only [Real.coe_toNNReal _ ht.le] using h

end BCCK.EuclideanGaussianClosedForm
