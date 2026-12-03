module

public import BCCK.InverseSpectralCutoff
public import Mathlib.LinearAlgebra.LinearPMap

/-! # Common complex-linear inverse cutoff convergence domain

The same actual complex continuous functional calculus operators are used on
every original vector. Their convergence domain is a genuine complex submodule
and their limit is a genuine partial complex-linear operator. Identification
with the exact finite-energy inverse is a separate theorem.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.SpectralCutoffDomain
open HeatResolventRangeCalculus

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
local notation "H" => Lp ℂ 2 μ
local notation "R" => HeatResolventComplexification.operator μ p hp hn hmass hsym r C hu hc
local notation "L" => calculus μ p hp hn hmass hsym r C hu hc hCK

local notation "ν" => ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK


/-- The same actual complex-linear cutoff operator is used for every original vector. -/
def operator (γ : ℝ) (hγ : 0 < γ) (n : ℕ) : H →L[ℂ] H :=
  L (InverseSpectralCutoff.cutoff γ hγ n)

/-- The literal convergence domain of the universal actual cutoff operators. -/
def domain (γ : ℝ) (hγ : 0 < γ) : Submodule ℂ H where
  carrier := {u | ∃ v, Tendsto (fun n ↦ operator μ p hp hn hmass hsym r C hu hc hCK γ hγ n u)
    atTop (𝓝 v)}
  zero_mem' := ⟨0, by simpa only [map_zero] using (tendsto_const_nhds (x := (0 : H)))⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simpa only [map_add] using ha.add hb⟩
  smul_mem' := by
    rintro a u ⟨v, hv⟩
    exact ⟨a • v, by simpa only [map_smul] using hv.const_smul a⟩

/-- The exact common domain is equivalently the literal Cauchy domain, by original L² completeness. -/
theorem mem_domain_iff_cauchy (γ : ℝ) (hγ : 0 < γ) (u : H) :
    u ∈ domain μ p hp hn hmass hsym r C hu hc hCK γ hγ ↔
      CauchySeq (fun n ↦ operator μ p hp hn hmass hsym r C hu hc hCK γ hγ n u) := by
  constructor
  · rintro ⟨v, hv⟩
    exact hv.cauchySeq
  · intro hu'
    exact ⟨_, hu'.tendsto_limUnder⟩

/-- A genuine common complex-linear cutoff limit on its actual convergence domain. -/
def inverse (γ : ℝ) (hγ : 0 < γ) :
    domain μ p hp hn hmass hsym r C hu hc hCK γ hγ →ₗ[ℂ] H where
  toFun u := Classical.choose u.property
  map_add' u v := by
    apply tendsto_nhds_unique (Classical.choose_spec (u + v).property)
    simpa only [Submodule.coe_add, map_add] using
      (Classical.choose_spec u.property).add (Classical.choose_spec v.property)
  map_smul' a u := by
    apply tendsto_nhds_unique (Classical.choose_spec (a • u).property)
    simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using (Classical.choose_spec u.property).const_smul a

/-- The actual universal complex-linear cutoffs converge to the common partial inverse. -/
theorem operator_tendsto_inverse (γ : ℝ) (hγ : 0 < γ)
    (u : domain μ p hp hn hmass hsym r C hu hc hCK γ hγ) :
    Tendsto (fun n ↦ operator μ p hp hn hmass hsym r C hu hc hCK γ hγ n u)
      atTop (𝓝 (inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ u)) :=
  Classical.choose_spec u.property

/-- A genuine partial complex-linear map, without a bounded-original-generator substitution. -/
def partialInverse (γ : ℝ) (hγ : 0 < γ) : H →ₗ.[ℂ] H where
  domain := domain μ p hp hn hmass hsym r C hu hc hCK γ hγ
  toFun := inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ

end BCCK.SpectralCutoffDomain
