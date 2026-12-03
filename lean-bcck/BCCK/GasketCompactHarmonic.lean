module
public import BCCK.GasketEnergyClosedness
public import BCCK.GasketFiniteTrace
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Compact minimum-energy extensions of arbitrary corner values -/

@[expose] public section
open Filter Function Set
open scoped ENNReal Topology
noncomputable section

namespace BCCK.GasketCompactHarmonic
open GasketCompactSet GasketAddresses GasketCellGluing GasketCellEnergy
open GasketEnergyLimit GasketContinuousEnergy GasketContinuousExtension

/-- Finite renormalized energy is continuous in the topology of pointwise convergence. -/
theorem continuous_finite_energy (n : ℕ) : Continuous (GasketEnergyLimit.energy n) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  exact tendsto_const_nhds.mul (GasketEnergyClosedness.rawEnergy_tendsto n id f
    (fun w j ↦ (continuous_apply (GasketCellResistance.cellMap w (vertex j))).continuousAt))

/-- Any prescribed corner values admit an energy minimizer on the compact gasket
whose range is contained in every closed interval containing those values. -/
theorem exists_minimizer (b : Fin 3 → ℝ) (l r : ℝ) (hb : ∀ j, b j ∈ Icc l r) :
    ∃ u : C(Compact,ℝ), (∀ j, u (corner j) = b j) ∧
      (∀ x : Compact, u x ∈ Icc l r) ∧
      formEnergy u = ENNReal.ofReal (PAM.GasketHarmonicExtension.boundaryEnergy (b 0) (b 1) (b 2)) := by
  let M := PAM.GasketHarmonicExtension.boundaryEnergy (b 0) (b 1) (b 2)
  let T : ℕ → Set (Plane → ℝ) := fun n ↦
    {f | (∀ x, f x ∈ Icc l r) ∧ (∀ j, f (vertex j) = b j) ∧ GasketEnergyLimit.energy n f ≤ M}
  have hclosed (n : ℕ) : IsClosed (T n) := by
    have hbox : IsClosed {f : Plane → ℝ | ∀ x, f x ∈ Icc l r} := by
      rw [show ({f : Plane → ℝ | ∀ x, f x ∈ Icc l r}) =
        ⋂ x : Plane, (fun f : Plane → ℝ ↦ f x) ⁻¹' Icc l r by ext f; simp]
      exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_apply x)
    have hbdy : IsClosed {f : Plane → ℝ | ∀ j, f (vertex j) = b j} := by
      rw [show ({f : Plane → ℝ | ∀ j, f (vertex j) = b j}) =
        ⋂ j : Fin 3, {f : Plane → ℝ | f (vertex j) = b j} by ext f; simp]
      exact isClosed_iInter fun j ↦ isClosed_eq (continuous_apply (vertex j)) continuous_const
    exact hbox.inter (hbdy.inter (isClosed_le (continuous_finite_energy n) continuous_const))
  have hcompact : IsCompact (T 0) := by
    apply (isCompact_univ_pi (fun _ : Plane ↦ isCompact_Icc (a := l) (b := r))).of_isClosed_subset
      (hclosed 0)
    exact fun _ hf x _ ↦ hf.1 x
  have hanti (n : ℕ) : T (n+1) ⊆ T n := fun f h ↦
    ⟨h.1,h.2.1,(energy_step n f).trans h.2.2⟩
  have hnonempty (n : ℕ) : (T n).Nonempty := by
    obtain ⟨g,h₀,h₁,h₂,he⟩ := GasketFiniteTrace.exists_finite_minimizer n (b 0) (b 1) (b 2)
    have hcorner (j : Fin 3) : g (vertex j) = b j := by
      fin_cases j
      · exact h₀
      · exact h₁
      · exact h₂
    let χ : ℝ → ℝ := fun t ↦ min (max t l) r
    have hlr : l ≤ r := (hb 0).1.trans (hb 0).2
    have hχ (x y : ℝ) : |χ x - χ y| ≤ |x-y| := by
      have H : LipschitzWith 1 χ := (LipschitzWith.id.max_const l).min_const r
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using H.dist_le_mul x y
    refine ⟨χ ∘ g,fun x ↦ ⟨le_min (le_max_right _ _) hlr,min_le_right _ _⟩,?_ ,?_⟩
    · intro j
      change χ (g (vertex j)) = b j
      rw [hcorner,show χ (b j) = min (max (b j) l) r from rfl,
        max_eq_left (hb j).1,min_eq_left (hb j).2]
    · calc
        GasketEnergyLimit.energy n (χ ∘ g) ≤ GasketEnergyLimit.energy n g :=
          mul_le_mul_of_nonneg_left (rawEnergy_contraction χ hχ n g) (pow_nonneg (by norm_num) n)
        _ = M := he
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hanti hnonempty hcompact hclosed
  have hT (n : ℕ) : f ∈ T n := Set.mem_iInter.mp hf n
  have hle : limitEnergy f ≤ ENNReal.ofReal M :=
    iSup_le (fun n ↦ ENNReal.ofReal_le_ofReal (hT n).2.2)
  have hlt : limitEnergy f < ∞ := hle.trans_lt ENNReal.ofReal_lt_top
  let u := extension f hlt
  have hcorner (j : Fin 3) : u (corner j) = b j :=
    (extension_word f hlt [] j).trans ((hT 0).2.1 j)
  have hM : GasketEnergyLimit.energy 0 f = M := by
    simp only [GasketEnergyLimit.energy,pow_zero,one_mul,rawEnergy,boundaryEnergy,(hT 0).2.1,M]
  refine ⟨u,hcorner,?_,?_⟩
  · intro x
    let c := (l+r)/2
    let B := (r-l)/2
    have hbounded (w : List (Fin 3)) (j : Fin 3) :
        |f (GasketCellResistance.cellMap w (vertex j))-c| ≤ B := by
      have h := (hT 0).1 (GasketCellResistance.cellMap w (vertex j))
      exact abs_le.mpr ⟨by dsimp [c,B]; linarith [h.1],by dsimp [c,B]; linarith [h.2]⟩
    have hlim : Tendsto (fun n ↦ |(GasketInterpolants.interpolant n f).value x-c|)
        atTop (𝓝 |u x-c|) :=
      ((((continuous_eval_const x).tendsto u).comp (extension_tendsto f hlt)).sub
        tendsto_const_nhds).abs
    have hbound : |u x-c| ≤ B := le_of_tendsto hlim (Eventually.of_forall fun n ↦
      GasketInterpolationBounds.interpolant_range n f c B hbounded x)
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hbound
    exact ⟨by dsimp [c,B] at hu₁; linarith,by dsimp [c,B] at hu₂; linarith⟩
  · rw [extension_energy]
    have hlow := energy_le_limit 0 f
    rw [hM] at hlow
    exact le_antisymm hle hlow

end BCCK.GasketCompactHarmonic
