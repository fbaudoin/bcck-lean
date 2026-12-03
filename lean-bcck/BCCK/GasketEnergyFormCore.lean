module
public import BCCK.GasketEnergyBoundedCore
public import BCCK.GasketEnergyLinearDomain
public import BCCK.HilbertBoundedCore
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The compactly supported core for the actual normalized gasket form norm -/

@[expose] public section
open Filter Function MeasureTheory Set
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyFormCore
open GasketDilationSpace GasketNormalizedMeasure GasketInfiniteEnergyDomain
open GasketEnergyLinearDomain

local notation "μ" => normalized
local notation "H" => Lp ℝ (2:ℝ≥0∞) μ
local notation "E" => GasketInfiniteEnergy.energy

/-- An identification with the finite-energy domain and the actual squared form norm
make its compactly supported subspace dense in the form norm. -/
theorem form_core_dense {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (e : V ≃ₗ[ℝ] submodule) (J : V →L[ℝ] H)
    (hJ : ∀ v, J v = (e v).val)
    (hnorm : ∀ v, ‖v‖^2 = ‖J v‖^2 + quadraticReal (e v)) :
    Dense {v : V | HasCompactSupport (profiles (e v))} := by
  have hJi : Injective J := by
    intro v w h
    apply e.injective
    exact Subtype.ext ((hJ v).symm.trans (h.trans (hJ w)))
  let p : V →ₗ[ℝ] (Space → ℝ) := profiles.comp e.toLinearMap
  let K : Submodule ℝ V :=
    { carrier := {v | HasCompactSupport (p v)}
      zero_mem' := by change HasCompactSupport (p 0); rw [p.map_zero]; exact HasCompactSupport.zero
      add_mem' := by
        intro x y hx hy
        change HasCompactSupport (p (x+y))
        rw [map_add]
        exact HasCompactSupport.add hx hy
      smul_mem' := by
        intro a x hx
        change HasCompactSupport (p (a • x))
        rw [map_smul]
        exact HasCompactSupport.smul_left hx }
  intro u
  obtain ⟨hu,hcu,hEu,he⟩ := representative_spec (e u)
  change hu.toLp (profiles (e u)) = (e u).val at he
  obtain ⟨g,hg,M,hM,hgs,hgE,ht⟩ :=
    GasketEnergyBoundedCore.exists_bounded_approximants (profiles (e u)) hcu hu hEu
  let G : ℕ → submodule := fun n ↦ ⟨(hg n).toLp (g n),
    ⟨g n,hg n,(g n).continuous,(hgE n).trans_lt hM,rfl⟩⟩
  let v : ℕ → V := fun n ↦ e.symm (G n)
  have hv (n : ℕ) : e (v n) = G n := e.apply_symm_apply _
  have hvg (n : ℕ) : profiles (e (v n)) = g n := by
    rw [hv]
    obtain ⟨hm,hc,_,h⟩ := representative_spec (G n)
    exact representative_unique _ _ hc (g n).continuous hm (hg n) h
  have hvK (n : ℕ) : v n ∈ K := by
    change HasCompactSupport (profiles (e (v n)))
    rw [hvg]
    exact hgs n
  have hJV (n : ℕ) : J (v n) = (hg n).toLp (g n) := by
    rw [hJ,hv]
  have ht' : Tendsto (fun n ↦ J (v n)) atTop (𝓝 (J u)) := by
    simpa only [hJV,hJ u,he] using ht
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:H)).mp
    (Metric.isBounded_range_of_tendsto _ ht')
  have hbn (n : ℕ) : ‖J (v n)‖ ≤ r := by
    have h := hr (mem_range_self n)
    rwa [Metric.mem_closedBall,dist_zero_right] at h
  have hr₀ : 0 ≤ r := (norm_nonneg _).trans (hbn 0)
  have hvE (n : ℕ) : quadraticReal (e (v n)) ≤ M.toReal := by
    change (E (profiles (e (v n)))).toReal ≤ M.toReal
    rw [hvg]
    exact ENNReal.toReal_mono hM.ne (hgE n)
  have hvB (n : ℕ) : ‖v n‖ ≤ Real.sqrt (r^2 + M.toReal) := by
    apply Real.le_sqrt_of_sq_le
    rw [hnorm]
    have hs : |‖J (v n)‖| ≤ |r| := by
      simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg hr₀] using hbn n
    exact add_le_add ((sq_le_sq).mpr hs) (hvE n)
  exact HilbertBoundedCore.mem_closure_of_bounded J hJi K u v hvK _ hvB ht'

end BCCK.GasketEnergyFormCore
