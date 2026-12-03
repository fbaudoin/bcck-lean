module
public import BCCK.DiscreteMarkovGrid

/-! # Endpoint distributions and exact twofold refinement of the discrete law -/

@[expose] public section
open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 600000

namespace BCCK.DiscreteGridMarginals
open DiscreteMarkovGrid

variable {X : Type*} [MeasurableSpace X]

private theorem map_prefix_last (K : Kernel X X) [IsMarkovKernel K] (x : X) (n : ℕ) :
    (prefixLaw K x n).map (last n) = (K ^ n) x := by
  induction n with
  | zero =>
    apply Measure.ext_of_lintegral
    intro f hf
    have hm : Measurable (fun a : Prefix X 0 ↦ f (last 0 a)) := hf.comp (measurable_last 0)
    rw [lintegral_map hf (measurable_last 0), lintegral_prefix_zero K x hm, pow_zero]
    change f x = ∫⁻ y, f y ∂Kernel.id x
    rw [Kernel.id_apply, lintegral_dirac' _ hf]
  | succ n ih =>
    apply Measure.ext_of_lintegral
    intro f hf
    have hm : Measurable (fun a : Prefix X (n+1) ↦ f (last (n+1) a)) :=
      hf.comp (measurable_last (n+1))
    rw [lintegral_map hf (measurable_last (n+1)), lintegral_prefix_succ K x n hm]
    simp only [last_append]
    have hk : Measurable (fun a ↦ ∫⁻ y, f y ∂K a) := hf.lintegral_kernel
    rw [← lintegral_map hk (measurable_last n), ih, pow_succ']
    exact (Kernel.lintegral_comp K (K ^ n) x hf).symm

/-- At grid index `n`, the point marginal is exactly the `n`-step transition. -/
theorem map_law_eval (K : Kernel X X) [IsMarkovKernel K] (x : X) (n : ℕ) :
    (law K x).map (fun a : ℕ → X ↦ a n) = (K ^ n) x := by
  change (law K x).map ((last n) ∘ (frestrictLe n)) = (K ^ n) x
  rw [← Measure.map_map (measurable_last n) (measurable_frestrictLe n),
    map_law_prefix K x n, map_prefix_last K x n]

/-- Restrict a trajectory to the even grid positions. -/
def evenSample (a : ℕ → X) (n : ℕ) : X := a (2*n)

@[fun_prop]
theorem measurable_evenSample : Measurable (evenSample (X := X)) :=
  Measurable.of_eval (fun n ↦ measurable_pi_apply (2*n))

private def evenPrefix (n : ℕ) (a : Prefix X (2*n)) : Prefix X n :=
  fun i ↦ a ⟨2*i.1, Finset.mem_Iic.mpr (Nat.mul_le_mul_left 2 (Finset.mem_Iic.mp i.2))⟩

private theorem measurable_evenPrefix (n : ℕ) : Measurable (evenPrefix (X := X) n) :=
  Measurable.of_eval (fun i ↦ measurable_pi_apply
    (⟨2*i.1, Finset.mem_Iic.mpr (Nat.mul_le_mul_left 2 (Finset.mem_Iic.mp i.2))⟩ : Finset.Iic (2*n)))

omit [MeasurableSpace X] in
private theorem last_evenPrefix (n : ℕ) (a : Prefix X (2*n)) :
    last n (evenPrefix n a) = last (2*n) a := rfl

private theorem append_eval_of_le (n : ℕ) (a : Prefix X n) (y : X) (i : ℕ) (hi : i ≤ n) :
    append n a y ⟨i, Finset.mem_Iic.mpr (hi.trans (Nat.le_succ n))⟩ =
      a ⟨i, Finset.mem_Iic.mpr hi⟩ :=
  congrFun (restrict_append n a y) ⟨i, Finset.mem_Iic.mpr hi⟩

private theorem evenPrefix_append_twice (n : ℕ) (a : Prefix X (2*n)) (y z : X) :
    evenPrefix (n+1) (append (2*n+1) (append (2*n) a y) z) = append n (evenPrefix n a) z := by
  funext i
  by_cases hi : i.1 ≤ n
  · have h2i := Nat.mul_le_mul_left 2 hi
    change (append (2*n+1) (append (2*n) a y) z) ⟨2*i.1, _⟩ = append n (evenPrefix n a) z i
    rw [append_eval_of_le _ _ _ _ (h2i.trans (Nat.le_succ (2*n))),
      append_eval_of_le _ _ _ _ h2i]
    exact (append_eval_of_le n (evenPrefix n a) z i.1 hi).symm
  · have he : i = ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext
      (le_antisymm (Finset.mem_Iic.mp i.2) (Nat.succ_le_of_lt (lt_of_not_ge hi)))
    subst i
    change last (2*n+1+1) (append (2*n+1) (append (2*n) a y) z) =
      last (n+1) (append n (evenPrefix n a) z)
    simp only [last_append]

private theorem map_prefix_even (K : Kernel X X) [IsMarkovKernel K] (x : X) (n : ℕ) :
    (prefixLaw K x (2*n)).map (evenPrefix n) = prefixLaw (K ∘ₖ K) x n := by
  induction n with
  | zero =>
    apply Measure.ext_of_lintegral
    intro f hf
    have hm : Measurable (fun a : Prefix X 0 ↦ f (evenPrefix 0 a)) :=
      hf.comp (measurable_evenPrefix 0)
    rw [lintegral_map hf (measurable_evenPrefix 0), lintegral_prefix_zero K x hm,
      lintegral_prefix_zero (K ∘ₖ K) x hf]
    rfl
  | succ n ih =>
    apply Measure.ext_of_lintegral
    intro f hf
    have hsample : Measurable (fun a : Prefix X (2*(n+1)) ↦ f (evenPrefix (n+1) a)) :=
      hf.comp (measurable_evenPrefix (n+1))
    rw [lintegral_map hf (measurable_evenPrefix (n+1))]
    change (∫⁻ a, f (evenPrefix (n+1) a) ∂prefixLaw K x (2*n+1+1)) =
      ∫⁻ b, f b ∂prefixLaw (K ∘ₖ K) x (n+1)
    rw [lintegral_prefix_succ K x (2*n+1) hsample,
      lintegral_prefix_succ (K ∘ₖ K) x n hf]
    let g : Prefix X n → ℝ≥0∞ := fun a ↦ ∫⁻ z, f (append n a z) ∂(K ∘ₖ K) (last n a)
    have happend (m : ℕ) : Measurable (fun az : Prefix X m × X ↦ append m az.1 az.2) :=
      (measurable_IicProdIoc (X := fun _ ↦ X)).comp
        (measurable_fst.prodMk (((MeasurableEquiv.piSingleton (X := fun _ ↦ X) m).measurable).comp
          measurable_snd))
    have hg : Measurable g := (hf.comp (happend n)).lintegral_kernel_prod_right'
      (κ := (K ∘ₖ K).comap (last n) (measurable_last n))
    change _ = ∫⁻ a, g a ∂prefixLaw (K ∘ₖ K) x n
    rw [← ih, lintegral_map hg (measurable_evenPrefix n)]
    let F : Prefix X (2*n+1) → ℝ≥0∞ := fun a ↦
      ∫⁻ z, f (evenPrefix (n+1) (append (2*n+1) a z)) ∂K (last (2*n+1) a)
    have hF : Measurable F :=
      (hsample.comp (happend (2*n+1))).lintegral_kernel_prod_right'
        (κ := K.comap (last (2*n+1)) (measurable_last (2*n+1)))
    change (∫⁻ a, F a ∂prefixLaw K x (2*n+1)) =
      ∫⁻ a, g (evenPrefix n a) ∂prefixLaw K x (2*n)
    rw [lintegral_prefix_succ K x (2*n) hF]
    apply lintegral_congr
    intro a
    change (∫⁻ y, ∫⁻ z,
      f (evenPrefix (n+1) (append (2*n+1) (append (2*n) a y) z))
      ∂K (last (2*n+1) (append (2*n) a y)) ∂K (last (2*n) a)) =
        ∫⁻ z, f (append n (evenPrefix n a) z) ∂(K ∘ₖ K) (last n (evenPrefix n a))
    simp only [last_append, evenPrefix_append_twice, last_evenPrefix]
    exact (Kernel.lintegral_comp K K _ (hf.comp ((happend n).comp
      (measurable_const.prodMk measurable_id)))).symm

/-- The whole even-index trajectory has the law with the two-step transition. -/
theorem map_law_evenSample (K : Kernel X X) [IsMarkovKernel K] (x : X) :
    (law K x).map evenSample = law (K ∘ₖ K) x := by
  let P : ∀ I : Finset ℕ, Measure ((i : I) → X) :=
    inducedFamily (X := fun _ ↦ X) (fun n ↦ prefixLaw (K ∘ₖ K) x n)
  have hp : IsProjectiveMeasureFamily (α := fun _ ↦ X) P :=
    Kernel.isProjectiveMeasureFamily_partialTraj (X := fun _ ↦ X) (step (K ∘ₖ K))
      (a := 0)
      (fun _ ↦ x)
  have hPI (n : ℕ) : P (Finset.Iic n) = prefixLaw (K ∘ₖ K) x n :=
    inducedFamily_Iic (X := fun _ ↦ X) (fun i ↦ prefixLaw (K ∘ₖ K) x i) n
  have h1 : IsProjectiveLimit (α := fun _ ↦ X) (law (K ∘ₖ K) x) P :=
    (isProjectiveLimit_nat_iff (X := fun _ ↦ X) hp _).mpr
      (fun n ↦ (map_law_prefix (K ∘ₖ K) x n).trans (hPI n).symm)
  have h2 : IsProjectiveLimit (α := fun _ ↦ X) ((law K x).map evenSample) P := by
    apply (isProjectiveLimit_nat_iff (X := fun _ ↦ X) hp _).mpr
    intro n
    rw [Measure.map_map (measurable_frestrictLe n) measurable_evenSample]
    have he : (frestrictLe n) ∘ (evenSample : (ℕ → X) → (ℕ → X)) =
        evenPrefix n ∘ frestrictLe (2*n) := rfl
    rw [he, ← Measure.map_map (measurable_evenPrefix n) (measurable_frestrictLe (2*n)),
      map_law_prefix K x (2*n), map_prefix_even K x n, hPI n]
  let : ∀ I, IsFiniteMeasure (P I) := fun I ↦ inferInstanceAs (IsFiniteMeasure (
    inducedFamily (X := fun _ ↦ X) (fun n ↦ prefixLaw (K ∘ₖ K) x n) I))
  exact h2.unique h1

end BCCK.DiscreteGridMarginals
