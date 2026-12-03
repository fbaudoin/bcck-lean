module

public import BCCK.ClosedHalfLineDyadicForward
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Exact resistance-domain identification on the closed positive interval blowup -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineDyadicCompatibility

open NestedIntervalReflectedLaw NestedIntervalDyadicEnergy ClosedHalfLineClosedForm
open ClosedHalfLineEvenExtension
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure ℝ)
local notation "j" => ClosedHalfLineClosedForm.inclusion

private theorem actual_openPos : Measure.IsOpenPosMeasure μ := by
  constructor
  intro s hs hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hs x hx
  exact (((ENNReal.ofReal_pos.mpr hr).trans_le
    (ClosedHalfLineLebesgue.ball_bounds x r hr).1).trans_le (measure_mono hsub)).ne'

private theorem graph_bound_for_rep (u : SpaceOfForm) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hrep : (j u : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x)
    (m n : ℕ) : graphEnergy ((2:ℝ)^m) f n ≤ energy u u := by
  obtain ⟨g,hgc,hgu,hg⟩ := exists_continuous_graph_rep u
  have hfc : Continuous (fun x : HalfLine ↦ f x) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have hgc' : Continuous (fun x : HalfLine ↦ g x) :=
    continuousOn_iff_continuous_domRestrict.mp hgc
  let pos : Measure.IsOpenPosMeasure μ := actual_openPos
  have hpoint : (fun x : HalfLine ↦ f x) = fun x : HalfLine ↦ g x :=
    (μ).eq_of_ae_eq (hrep.symm.trans hgu) hfc hgc'
  have heq : graphEnergy ((2:ℝ)^m) f n = graphEnergy ((2:ℝ)^m) g n := by
    rw [graphEnergy, graphEnergy]
    apply Finset.sum_congr rfl
    intro k _
    have hv (i : ℕ) : 0 ≤ vertex ((2:ℝ)^m) n i := by unfold vertex step; positivity
    exact congrArg₂ (fun a b : ℝ ↦ (a-b)^2 / step ((2:ℝ)^m) n)
      (congrFun hpoint ⟨_,hv (k+1)⟩) (congrFun hpoint ⟨_,hv k⟩)
  exact heq ▸ hg m n

/-- The original reflecting form has exactly the continuous finite-resistance
representatives in the original half-line Lebesgue \(L^2\) space. -/
theorem mem_range_iff_bdd_graphEnergy (v : HalfL2) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hrep : (v : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x) :
    v ∈ Set.range j ↔ ∃ B : ℝ, ∀ m n : ℕ, graphEnergy ((2:ℝ)^m) f n ≤ B := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨energy u u, graph_bound_for_rep u f hf hrep⟩
  · rintro ⟨B,hB⟩
    obtain ⟨u,hu,_⟩ := exists_form_energy_of_bdd_graphEnergy v f hf hrep B hB
    exact ⟨u,hu⟩

theorem mem_range_iff_exists_bdd_graphEnergy (v : HalfL2) :
    v ∈ Set.range j ↔ ∃ f : ℝ → ℝ, ContinuousOn f (Ici 0) ∧
      ((v : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x) ∧
      ∃ B : ℝ, ∀ m n : ℕ, graphEnergy ((2:ℝ)^m) f n ≤ B := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨f,hf,hr,hG⟩ := exists_continuous_graph_rep u
    exact ⟨f,hf,hr,energy u u,hG⟩
  · rintro ⟨f,hf,hrep,B,hB⟩
    exact (mem_range_iff_bdd_graphEnergy v f hf hrep).2 ⟨B,hB⟩

/-- The original form energy is the least upper bound of the graph energies
over both blowup and refinement, with the same unit initial conductance. -/
theorem energy_isLUB_graphEnergy (u : SpaceOfForm) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hrep : (j u : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x) :
    IsLUB (Set.range fun p : ℕ × ℕ ↦ graphEnergy ((2:ℝ)^p.1) f p.2) (energy u u) := by
  constructor
  · rintro _ ⟨⟨m,n⟩,rfl⟩
    exact graph_bound_for_rep u f hf hrep m n
  · intro b hb
    have hbound (m n : ℕ) : graphEnergy ((2:ℝ)^m) f n ≤ b := hb ⟨(m,n),rfl⟩
    obtain ⟨w,hw,hE⟩ := exists_form_energy_of_bdd_graphEnergy (j u) f hf hrep b hbound
    have heq : w = u := injective_inclusion hw
    obtain ⟨_,_,hloc,hall⟩ := blowup_deriv_memLp f hf b hbound
    rw [heq] at hE
    rw [hE]
    exact le_of_tendsto hall (Eventually.of_forall fun m ↦
      le_of_tendsto (hloc m) (Eventually.of_forall (hbound m)))

theorem energy_eq_sSup_graphEnergy (u : SpaceOfForm) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hrep : (j u : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x) :
    energy u u = sSup (Set.range fun p : ℕ × ℕ ↦ graphEnergy ((2:ℝ)^p.1) f p.2) :=
  ((energy_isLUB_graphEnergy u f hf hrep).csSup_eq ⟨_,⟨(0,0),rfl⟩⟩).symm

end BCCK.ClosedHalfLineDyadicCompatibility
