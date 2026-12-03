module
public import BCCK.ClosedHalfLineSemigroup
public import BCCK.OriginalFormLattice
public import BCCK.OriginalFormNormalContraction
public import BCCK.SemigroupFormWeakGraph

/-! # The actual closed form of reflected Gaussian heat -/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineClosedForm

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity ClosedHalfLineHeatKernel
local notation "X" => HalfLine
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "q" => imageKernel
local notation "C" => ClosedHalfLineHeatKernel.upperConstant
local notation "s" => semigroup
local notation "hc" => continuousOn_kernel
local notation "hn" => properties.nonneg
local notation "hm" => properties.mass
local notation "hs" => (fun t (_ : 0 < t) x y ↦ properties.symmetric t x y)

theorem upper : ∀ t > 0, ∀ x y, q t x y ≤ C*t^(-(1/2:ℝ)) := uniform_upper_source

local notation "con" => OriginalHeatContraction.norm_apply_le μ q hc hn hm hs (1/2) C upper s
local notation "sym" => OriginalHeatContraction.inner_operator μ q hc hn hm hs (1/2) C upper s

/-- The shifted-energy completion taken with the original reflected Gaussian operators. -/
abbrev SpaceOfForm := OriginalHeatEnergy.Space μ q hc hn hm hs (1/2) C upper s

/-- The actual inclusion into half-line Lebesgue L². -/
abbrev inclusion : SpaceOfForm →L[ℝ] Lp ℝ 2 μ :=
  OriginalHeatEnergy.inclusion μ q hc hn hm hs (1/2) C upper s

abbrev energy (u v : SpaceOfForm) : ℝ := OriginalHeatEnergy.energy μ q hc hn hm hs (1/2) C upper s u v

theorem injective_inclusion : Function.Injective inclusion :=
  OriginalHeatEnergy.injective_inclusion μ q hc hn hm hs (1/2) C upper s

theorem dense_inclusion : DenseRange inclusion :=
  OriginalFormLattice.denseRange_inclusion μ q hc hn hm hs (1/2) C upper s

theorem associated (f a : Lp ℝ 2 μ) :
    ClosedFormAssociation.WeakGraph inclusion f a ↔ (f,a) ∈ semigroup.generator.graph :=
  (SemigroupFormWeakGraph.associated semigroup.operator semigroup.continuous con sym semigroup.comp semigroup.zero f a).trans
    (semigroup.graph f a)

theorem normal_contraction (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0) (u : SpaceOfForm) :
    ∃ v : SpaceOfForm, (inclusion v : X → ℝ) =ᵐ[μ] (φ ∘ (inclusion u : X → ℝ)) ∧
      energy v v ≤ energy u u := by
  obtain ⟨v,hv,he⟩ := OriginalFormNormalContraction.normal_contraction μ q hc hn hm hs (1/2) C upper s
    φ hφ hφ0 u
  change inclusion v = _ at hv
  refine ⟨v,?_,he⟩
  rw [hv]
  exact DominatedKernelNormalContraction.normalMap_ae μ φ hφ hφ0 (inclusion u)

theorem norm_sq (u : SpaceOfForm) : ‖u‖^2 = ‖inclusion u‖^2 + energy u u :=
  OriginalHeatEnergy.norm_sq μ q hc hn hm hs (1/2) C upper s u

end BCCK.ClosedHalfLineClosedForm
