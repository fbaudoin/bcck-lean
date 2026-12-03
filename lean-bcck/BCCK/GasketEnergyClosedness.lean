module
public import BCCK.GasketContinuousEnergy
public import Mathlib.Topology.Sequences

/-! Uniform lower semicontinuity of the ACTUAL continuum energy, derived from the literal
finite cell polynomials. No closedness or form-existence certificate is supplied. -/
@[expose] public section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.GasketEnergyClosedness
open GasketCompactSet GasketAddresses GasketCellGluing
  GasketMeshWords GasketCellResistance
  GasketEnergyLimit GasketContinuousEnergy

variable {A : Type*} {l : Filter A}

/-- Each finite energy polynomial passes to a limit of its literal mesh evaluations. -/
theorem rawEnergy_tendsto (n : ℕ) (F : A → Plane → ℝ) (f : Plane → ℝ)
    (h : ∀ w : List (Fin 3), ∀ j : Fin 3,
      Tendsto (fun a ↦ F a (cellMap w (vertex j))) l (𝓝 (f (cellMap w (vertex j))))) :
    Tendsto (fun a ↦ rawEnergy n (F a)) l (𝓝 (rawEnergy n f)) := by
  induction n generalizing F f with
  | zero =>
    change Tendsto (fun a ↦ (F a (vertex 0)-F a (vertex 1))^2 +
      (F a (vertex 0)-F a (vertex 2))^2 + (F a (vertex 1)-F a (vertex 2))^2) l _
    exact ((((h [] 0).sub (h [] 1)).pow 2).add
      (((h [] 0).sub (h [] 2)).pow 2)).add (((h [] 1).sub (h [] 2)).pow 2)
  | succ n ih =>
    simp only [rawEnergy,Fin.sum_univ_three]
    have hi (i : Fin 3) := ih (fun a ↦ F a ∘ map i) (f ∘ map i) (fun w j ↦ h (i::w) j)
    exact ((hi 0).add (hi 1)).add (hi 2)

/-- The actual normalized finite energy is continuous under uniform convergence on K. -/
theorem energy_tendsto (n : ℕ) (u : A → C(Compact,ℝ)) (v : C(Compact,ℝ))
    (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun a ↦ energy n (planeVersion (u a))) l (𝓝 (energy n (planeVersion v))) := by
  have h := rawEnergy_tendsto n (fun a ↦ planeVersion (u a)) (planeVersion v) (by
    intro w j
    simp only [planeVersion_word]
    exact (continuous_eval_const (cellWord w (corner j))).tendsto v |>.comp hu)
  exact tendsto_const_nhds.mul h

/-- Every genuine energy sublevel is closed under a uniform limit; only an eventual bound is needed. -/
theorem energy_bound_of_tendsto [NeBot l] (u : A → C(Compact,ℝ)) (v : C(Compact,ℝ))
    (hu : Tendsto u l (𝓝 v)) (M : ℝ) (h₀ : 0 ≤ M)
    (hM : ∀ᶠ a in l, formEnergy (u a) ≤ ENNReal.ofReal M) :
    formEnergy v ≤ ENNReal.ofReal M := by
  apply iSup_le
  intro n
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto (energy_tendsto n u v hu)
  filter_upwards [hM] with a ha
  exact (ENNReal.ofReal_le_ofReal_iff h₀).mp ((energy_le_limit n (planeVersion (u a))).trans ha)

/-- The original continuous energy sublevels are truly closed in the uniform topology. -/
theorem isClosed_sublevel (M : ℝ) (hM : 0 ≤ M) :
    IsClosed {u : C(Compact,ℝ) | formEnergy u ≤ ENNReal.ofReal M} := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  exact energy_bound_of_tendsto u v hv M hM (Filter.Eventually.of_forall hu)

end BCCK.GasketEnergyClosedness
