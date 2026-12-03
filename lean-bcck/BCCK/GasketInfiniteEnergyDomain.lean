module
public import BCCK.GasketInfiniteEnergyClosed
public import BCCK.GasketBallVolume
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The closed finite-energy domain on the gasket's original L² space -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketInfiniteEnergyDomain
open GasketDilationSpace GasketNormalizedMeasure GasketInfinitePaths

local notation "μ" => normalized
local notation "E" => GasketInfiniteEnergy.energy

/-- The original normalized measure is strictly positive on every nonempty open set. -/
theorem openPos : Measure.IsOpenPosMeasure μ := by
  refine ⟨fun U hU hnon ↦ ?_⟩
  obtain ⟨x,hx⟩ := hnon
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨c,C,hc,hC,H⟩ := GasketBallVolume.ahlfors
  have hin : GasketBallVolume.ball x r ⊆ U :=
    fun y hy ↦ hs ((GasketIntrinsicMetric.euclidean_le y x).trans_lt hy)
  exact ((ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hr _))).trans_le
    (((H x r hr).1).trans (measure_mono hin))).ne'

/-- Continuous representatives of a normalized L² class are unique. -/
theorem representative_unique (u v : Space → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hu₂ : MemLp u 2 μ) (hv₂ : MemLp v 2 μ) (h : hu₂.toLp u = hv₂.toLp v) : u = v := by
  let : Measure.IsOpenPosMeasure μ := openPos
  have hae : u =ᵐ[μ] v := hu₂.coeFn_toLp.symm.trans (h.symm ▸ hv₂.coeFn_toLp)
  exact Measure.eq_of_ae_eq hae hu hv

local notation "H" => Lp ℝ (2:ℝ≥0∞) μ

/-- Classes represented by continuous finite-energy functions on the original gasket. -/
def domain : Set H := {f | ∃ (u : Space → ℝ) (hu : MemLp u 2 μ),
  Continuous u ∧ E u < ∞ ∧ hu.toLp u = f}

/-- The unique continuous representative of a class in the finite-energy domain. -/
def representative (f : domain) : Space → ℝ := f.property.choose

theorem representative_spec (f : domain) : ∃ h : MemLp (representative f) 2 μ,
    Continuous (representative f) ∧ E (representative f) < ∞ ∧
    h.toLp (representative f) = f := f.property.choose_spec

/-- The finite quadratic energy on the actual L² classes, stated in nonnegative extended reals. -/
def quadratic (f : domain) : ℝ≥0∞ := E (representative f)

theorem quadratic_finite (f : domain) : quadratic f < ∞ :=
  f.property.choose_spec.choose_spec.2.1

/-- The lifted energy takes the original value on every continuous representative. -/
theorem quadratic_eq (f : domain) (u : Space → ℝ) (hu : Continuous u)
    (hu₂ : MemLp u 2 μ) (heq : hu₂.toLp u = f) : quadratic f = E u := by
  obtain ⟨hm,hc,_,h⟩ := representative_spec f
  exact congrArg E (representative_unique _ _ hc hu hm hu₂ (h.trans heq.symm))

/-- Completeness in L² together with the energy of differences, on the lifted domain. -/
theorem complete (f : ℕ → domain) (hL : CauchySeq (fun n ↦ (f n : H)))
    (hE : GasketInfiniteEnergyCauchy.EnergyCauchy (fun n ↦ representative (f n))) :
    ∃ g : domain, Tendsto (fun n ↦ (f n : H)) atTop (𝓝 (g : H)) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        E (representative (f n) - representative g) ≤ ENNReal.ofReal ε := by
  choose hm hc he h using fun n ↦ representative_spec (f n)
  have hf : CauchySeq (fun n ↦ (hm n).toLp (representative (f n))) := by
    simpa only [h] using hL
  obtain ⟨v,hv,hvc,hve,ht,hconv⟩ :=
    GasketInfiniteEnergyClosed.closed_form_limit (fun n ↦ representative (f n)) hc hm he hf hE
  let g : domain := ⟨hv.toLp v,⟨v,hv,hvc,hve,rfl⟩⟩
  have hg : representative g = v := by
    obtain ⟨hm',hc',_,h'⟩ := representative_spec g
    exact representative_unique _ _ hc' hvc hm' hv h'
  refine ⟨g,?_,?_⟩
  · simpa only [h] using ht
  · simpa only [hg] using hconv

end BCCK.GasketInfiniteEnergyDomain
