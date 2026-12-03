module
public import BCCK.GasketContinuousExtension

/-! The continuous extension preserves the original literal mesh energy exactly.
This defines the candidate energy on C(K) and proves its null space and contraction law;
completeness, finite-energy separation and the associated generator are separate. -/
@[expose] public section
open Set Function
open scoped ENNReal
noncomputable section
namespace BCCK.GasketContinuousEnergy
open GasketCompactSet GasketAddresses GasketContinuousExtension
  GasketCellGluing GasketMeshWords
  GasketEnergyLimit GasketCellResistance

/-- A canonical ambient version; values off K are immaterial to every actual cell energy. -/
def planeVersion (u : C(Compact,ℝ)) : Plane → ℝ :=
  Function.extend Subtype.val u (fun _ ↦ 0)

theorem planeVersion_at (u : C(Compact,ℝ)) (x : Compact) : planeVersion u x.val = u x :=
  Subtype.val_injective.extend_apply _ _ _

theorem planeVersion_word (u : C(Compact,ℝ)) (w : List (Fin 3)) (j : Fin 3) :
    planeVersion u (cellMap w (vertex j)) = u (cellWord w (corner j)) := by
  have h := planeVersion_at u (cellWord w (corner j))
  simpa only [cellWord_val,corner] using h

/-- Equality at genuine mesh vertices suffices for equality of each actual cell-energy sum. -/
theorem rawEnergy_congr (n : ℕ) (f g : Plane → ℝ)
    (h : ∀ w : List (Fin 3), ∀ j : Fin 3, f (cellMap w (vertex j)) = g (cellMap w (vertex j))) :
    rawEnergy n f = rawEnergy n g := by
  induction n generalizing f g with
  | zero =>
    have h₀ := h [] 0
    have h₁ := h [] 1
    have h₂ := h [] 2
    change GasketCellEnergy.boundaryEnergy f =
      GasketCellEnergy.boundaryEnergy g
    simp only [GasketCellEnergy.boundaryEnergy]
    rw [show f (vertex 0) = g (vertex 0) from h₀,
      show f (vertex 1) = g (vertex 1) from h₁,show f (vertex 2) = g (vertex 2) from h₂]
  | succ n ih =>
    simp only [rawEnergy]
    apply Finset.sum_congr rfl
    intro i _
    apply ih (f ∘ map i) (g ∘ map i)
    intro w j
    exact h (i::w) j

theorem limitEnergy_congr (f g : Plane → ℝ)
    (h : ∀ w : List (Fin 3), ∀ j : Fin 3, f (cellMap w (vertex j)) = g (cellMap w (vertex j))) :
    limitEnergy f = limitEnergy g := by
  unfold limitEnergy
  congr 1
  funext n
  simp only [energy,rawEnergy_congr n f g h]

/-- The candidate continuum energy, defined by the original increasing finite approximations. -/
def formEnergy (u : C(Compact,ℝ)) : ℝ≥0∞ := limitEnergy (planeVersion u)

/-- No energy is created or lost in the actual continuous extension. -/
theorem extension_energy (f : Plane → ℝ) (hf : limitEnergy f < ⊤) :
    formEnergy (extension f hf) = limitEnergy f := by
  apply limitEnergy_congr
  intro w j
  rw [planeVersion_word,extension_word]

/-- A continuous function already is the uniquely constructed continuous mesh extension. -/
theorem extension_planeVersion (u : C(Compact,ℝ)) (hu : formEnergy u < ⊤) :
    extension (planeVersion u) hu = u := by
  apply (extension_unique (planeVersion u) hu u _).symm
  intro w j
  exact (planeVersion_word u w j).symm

/-- The actual continuum finite-energy values obey a uniform resistance bound from q0. -/
theorem value_bound (u : C(Compact,ℝ)) (hu : formEnergy u < ⊤) (x : Compact) :
    |u x-u (corner 0)| ≤ Real.sqrt (formEnergy u).toReal := by
  have h := extension_bound (planeVersion u) hu x
  rw [extension_planeVersion u hu] at h
  simpa only [formEnergy,← show (corner 0).val = vertex 0 from rfl,planeVersion_at] using h

/-- The null space on the ACTUAL compact is precisely the constants. -/
theorem zero_iff_constant (u : C(Compact,ℝ)) :
    formEnergy u = 0 ↔ ∃ c : ℝ, ∀ x : Compact, u x = c := by
  constructor
  · intro h
    have hu : formEnergy u < ⊤ := by rw [h]; exact ENNReal.zero_lt_top
    refine ⟨u (corner 0),fun x ↦ ?_⟩
    have hb := value_bound u hu x
    rw [h,ENNReal.toReal_zero,Real.sqrt_zero] at hb
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)
  · rintro ⟨c,hc⟩
    change limitEnergy (planeVersion u) = 0
    rw [limitEnergy_congr (planeVersion u) (fun _ ↦ c) (fun w j ↦
      (planeVersion_word u w j).trans (hc _))]
    exact limitEnergy_const c

/-- Every continuous scalar1-Lipschitz contraction decreases the exact continuum energy. -/
theorem contraction (u : C(Compact,ℝ)) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : ∀ a b, |χ a-χ b| ≤ |a-b|) :
    formEnergy ⟨χ ∘ u,hχ.comp u.continuous⟩ ≤ formEnergy u := by
  change limitEnergy (planeVersion ⟨χ ∘ u,hχ.comp u.continuous⟩) ≤ limitEnergy (planeVersion u)
  rw [limitEnergy_congr (planeVersion ⟨χ ∘ u,hχ.comp u.continuous⟩) (χ ∘ planeVersion u) (by
    intro w j
    rw [planeVersion_word,Function.comp_apply,planeVersion_word]
    rfl)]
  exact limitEnergy_contraction χ hc (planeVersion u)

end BCCK.GasketContinuousEnergy
