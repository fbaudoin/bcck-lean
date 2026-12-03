module
public import BCCK.GasketCellEnergy

/-! Uniqueness is on the actual six-point set, not on arbitrary ambient functions whose
values outside those vertices are unrestricted. -/
@[expose] public section
noncomputable section
namespace BCCK.GasketPhysicalMinimizer
open GasketCompactSet GasketCellEnergy

abbrev Vertices := Set.range point

def enumeration : Fin 6 ≃ Vertices := Equiv.ofInjective point point_injective

def energy (f : Vertices → ℝ) : ℝ := valuesEnergy (f ∘ enumeration)

def Boundary (f : Vertices → ℝ) (a b c : ℝ) : Prop :=
  GasketCellEnergy.Boundary (f ∘ enumeration) a b c

def extension (a b c : ℝ) : Vertices → ℝ := harmonic a b c ∘ enumeration.symm

theorem enumeration_value (i : Fin 6) : (enumeration i).val = point i := rfl

theorem extension_boundary (a b c : ℝ) : Boundary (extension a b c) a b c := by
  simpa [Boundary, extension, Function.comp_def] using harmonic_boundary a b c

theorem extension_energy (a b c : ℝ) : energy (extension a b c) =
    (3/5 : ℝ) * PAM.GasketHarmonicExtension.boundaryEnergy a b c := by
  simpa [energy, extension, Function.comp_def] using harmonic_energy a b c

/-- The actual six-point energy is the literal three-cell energy of every ambient extension. -/
theorem energy_restrict (f : Plane → ℝ) :
    energy (fun v : Vertices ↦ f v.val) = firstEnergy f := by
  change valuesEnergy (fun i ↦ f (point i)) = firstEnergy f
  exact (firstEnergy_six f).symm

/-- Existence and uniqueness over genuine functions on the actual shared-vertex union. -/
theorem unique_minimizer (a b c : ℝ) : ∃! f : Vertices → ℝ,
    Boundary f a b c ∧ ∀ g, Boundary g a b c → energy f ≤ energy g := by
  refine ⟨extension a b c, ⟨extension_boundary a b c, ?_⟩, ?_⟩
  · intro g hg
    rw [extension_energy]
    exact values_lower a b c (g ∘ enumeration) hg
  · intro g hg
    have he : energy g = (3/5 : ℝ) * PAM.GasketHarmonicExtension.boundaryEnergy a b c := by
      apply le_antisymm
      · simpa only [extension_energy] using hg.2 (extension a b c) (extension_boundary a b c)
      · exact values_lower a b c (g ∘ enumeration) hg.1
    have hv := values_eq_harmonic a b c (g ∘ enumeration) hg.1 he
    funext v
    simpa [Function.comp_def, extension] using congrFun hv (enumeration.symm v)

end BCCK.GasketPhysicalMinimizer
