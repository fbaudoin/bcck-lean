module

public import BCCK.DiscreteMarkovGrid

/-! # The exact law of an observed Markov grid -/

@[expose] public section

open Finset Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 900000

namespace BCCK.ObservedMarkovGrid
open DiscreteMarkovGrid

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (K : Kernel X X) [IsMarkovKernel K]
  (Y : ℕ → Ω → X) (hY : ∀ n, Measurable (Y n))

def observedPrefix (n : ℕ) (ω : Ω) : Prefix X n := fun j ↦ Y j ω

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem last_prefix (n : ℕ) (ω : Ω) : last n (observedPrefix Y n ω) = Y n ω := rfl

include hY in
theorem measurable_prefix (n : ℕ) : Measurable (observedPrefix Y n) :=
  measurable_pi_iff.mpr fun j ↦ hY j

/-- The one-step conditional transition written on each measurable past event. -/
def PrefixStep : Prop :=
  ∀ (n : ℕ) (A : Set (Prefix X n)) (B : Set X), MeasurableSet A → MeasurableSet B →
    P ((observedPrefix Y n ⁻¹' A) ∩ (Y (n+1) ⁻¹' B)) =
      ∫⁻ a in A, K (last n a) B ∂P.map (observedPrefix Y n)

include hY in
/-- The next state and its observed past have the corresponding composition-product law. -/
theorem map_pair (hstep : PrefixStep P K Y) (n : ℕ) :
    P.map (fun ω ↦ (observedPrefix Y n ω, Y (n+1) ω)) = (P.map (observedPrefix Y n)) ⊗ₘ step K n := by
  have hmeas := (measurable_prefix Y hY n).prodMk (hY (n+1))
  have : IsProbabilityMeasure (P.map (fun ω ↦ (observedPrefix Y n ω, Y (n+1) ω))) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map (observedPrefix Y n)) :=
    ⟨by rw [Measure.map_apply (measurable_prefix Y hY n) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hmeas (hA.prod hB), Measure.compProd_apply_prod hA hB]
  exact hstep n A B hA hB

omit [MeasurableSpace Ω] in
private theorem append_prefix (n : ℕ) (ω : Ω) :
    append n (observedPrefix Y n ω) (Y (n+1) ω) = observedPrefix Y (n+1) ω := by
  ext j
  simpa [append, IicProdIoc, MeasurableEquiv.piSingleton, observedPrefix] using
    (show (if h : (j:ℕ) ≤ n then Y j ω else Y (n+1) ω) = Y j ω from by
      split
      · rfl
      · congr 1
        exact (le_antisymm (Finset.mem_Iic.mp j.property) (by omega)).symm)

include hY in
/-- Every observed prefix is the exact corresponding original Markov prefix. -/
theorem map_prefix (x : X) (hzero : ∀ᵐ ω ∂P, Y 0 ω = x)
    (hstep : PrefixStep P K Y) (n : ℕ) :
    P.map (observedPrefix Y n) = prefixLaw K x n := by
  induction n with
  | zero =>
    apply Measure.ext
    intro A hA
    have hconstant : observedPrefix Y 0 =ᵐ[P] fun _ ↦ fun _ ↦ x := by
      filter_upwards [hzero] with ω hω
      ext j
      have hj : (j:ℕ) = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp j.property)
      simpa only [observedPrefix, hj] using hω
    rw [Measure.map_congr hconstant, Measure.map_const, measure_univ, one_smul]
    simp only [prefixLaw, Kernel.partialTraj_self, Kernel.id_apply]
  | succ n ih =>
    apply Measure.ext
    intro A hA
    let f : Prefix X (n+1) → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator hA
    have hPair := (measurable_prefix Y hY n).prodMk (hY (n+1))
    have hApp : Measurable (fun z : Prefix X n × X ↦ append n z.1 z.2) := by
      exact (measurable_IicProdIoc (X := fun _ ↦ X) (m := n) (n := n+1)).comp
        (measurable_fst.prodMk ((MeasurableEquiv.piSingleton (X := fun _ ↦ X) n).measurable.comp
          measurable_snd))
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
    change ∫⁻ b, f b ∂P.map (observedPrefix Y (n+1)) = ∫⁻ b, f b ∂prefixLaw K x (n+1)
    rw [lintegral_map hf (measurable_prefix Y hY (n+1))]
    simp_rw [← append_prefix Y n]
    change (∫⁻ ω, (f ∘ fun z : Prefix X n × X ↦ append n z.1 z.2)
      (observedPrefix Y n ω, Y (n+1) ω) ∂P) = _
    rw [← lintegral_map (hf.comp hApp) hPair, map_pair P K Y hY hstep n, ih,
      Measure.lintegral_compProd (hf.comp hApp), lintegral_prefix_succ K x n hf]
    rfl

include hY in
/-- The full observed grid law is determined by the given starting point
and its genuine one-step transition on the observed past. -/
theorem map_grid (x : X) (hzero : ∀ᵐ ω ∂P, Y 0 ω = x)
    (hstep : PrefixStep P K Y) :
    P.map (fun ω n ↦ Y n ω) = law K x := by
  let F (ω : Ω) (n : ℕ) := Y n ω
  have hF : Measurable F := measurable_pi_iff.mpr hY
  let : IsProbabilityMeasure (P.map F) := ⟨by rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hpre (n : ℕ) : (P.map F).map (frestrictLe n) = (law K x).map (frestrictLe n) := by
    rw [Measure.map_map (measurable_frestrictLe n) hF, map_law_prefix]
    exact map_prefix P K Y hY x hzero hstep n
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ ↦ X))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro C hC
    obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders C).mp hC
    let n := I.sup id
    let read (a : Prefix X n) (j : I) := a ⟨j, Finset.mem_Iic.mpr (show j.val ≤ I.sup id from Finset.le_sup (f := id) j.property)⟩
    have hread : Measurable read := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have he : (fun y : ℕ → X ↦ I.restrict y) = read ∘ (frestrictLe n) := by
      funext y j
      rfl
    have h := congrArg (fun R : Measure (Prefix X n) ↦ R.map read) (hpre n)
    rw [Measure.map_map hread (measurable_frestrictLe n),
      Measure.map_map hread (measurable_frestrictLe n), ← he] at h
    have hU' := congrArg (fun M : Measure ((i : I) → X) ↦ M U) h
    have hRestrict : Measurable (fun y : ℕ → X ↦ I.restrict y) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
    rw [Measure.map_apply hRestrict hU, Measure.map_apply hRestrict hU] at hU'
    exact hU'
  · simp

end BCCK.ObservedMarkovGrid
