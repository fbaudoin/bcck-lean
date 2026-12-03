module
public import BCCK.DyadicPathMarginals

/-! # Exact future transition from a finite Markov-grid past -/

@[expose] public section
open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DiscreteGridConditional
open DiscreteMarkovGrid

variable {X : Type*} [MeasurableSpace X]

private theorem prefix_future (K : Kernel X X) [IsMarkovKernel K] (x : X)
    (n m : ℕ) {W : Prefix X n → ℝ≥0∞} (hW : Measurable W)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ b, W (frestrictLe₂ (π := fun _ ↦ X) (Nat.le_add_right n m) b)*g (last (n+m) b)
      ∂prefixLaw K x (n+m)) =
    ∫⁻ a, W a*(∫⁻ y, g y ∂(K^m) (last n a)) ∂prefixLaw K x n := by
  induction m generalizing g with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    apply lintegral_congr
    intro a
    change W a * g (last n a) = W a * ∫⁻ y, g y ∂Kernel.id (last n a)
    rw [Kernel.id_apply, lintegral_dirac' _ hg]
  | succ m ih =>
    let Pg : X → ℝ≥0∞ := fun u ↦ ∫⁻ y, g y ∂K u
    have hPg : Measurable Pg := hg.lintegral_kernel
    let r : Prefix X (n+m+1) → Prefix X n := frestrictLe₂ (π := fun _ ↦ X) (Nat.le_add_right n (m+1))
    have hr : Measurable r := measurable_frestrictLe₂ _
    change (∫⁻ b, W (r b)*g (last (n+m+1) b) ∂prefixLaw K x (n+m+1)) = _
    have hf : Measurable (fun b ↦ W (r b)*g (last (n+m+1) b)) :=
      (hW.comp hr).mul (hg.comp (measurable_last _))
    rw [lintegral_prefix_succ K x (n+m) hf]
    calc
      _ = ∫⁻ a, W (frestrictLe₂ (π := fun _ ↦ X) (Nat.le_add_right n m) a)*Pg (last (n+m) a)
          ∂prefixLaw K x (n+m) := by
        apply lintegral_congr
        intro a
        have happ (y : X) :
            r (append (n+m) a y) = frestrictLe₂ (π := fun _ ↦ X) (Nat.le_add_right n m) a := by
          have h := congrFun (frestrictLe₂_comp_frestrictLe₂
            (π := fun _ ↦ X) (Nat.le_add_right n m) (Nat.le_succ (n+m))) (append (n+m) a y)
          simpa only [comp_apply, restrict_append, r] using h.symm
        simp_rw [happ, last_append, lintegral_const_mul _ hg, Pg]
      _ = ∫⁻ a, W a*(∫⁻ y, Pg y ∂(K^m) (last n a)) ∂prefixLaw K x n := ih hPg
      _ = _ := by
        apply lintegral_congr
        intro a
        have hpow : K^(m+1) = K ∘ₖ (K^m) := by
          rw [add_comm m, Kernel.pow_add, pow_one]
        rw [hpow, Kernel.lintegral_comp _ _ _ hg]

/-- Every measurable prefix observable can test the exact transition to a future grid time. -/
theorem lintegral_future (K : Kernel X X) [IsMarkovKernel K] (x : X)
    (n m : ℕ) {W : Prefix X n → ℝ≥0∞} (hW : Measurable W)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, W (frestrictLe n a)*g (a (n+m)) ∂law K x) =
      ∫⁻ a, W (frestrictLe n a)*(∫⁻ y, g y ∂(K^m) (a n)) ∂law K x := by
  let f (b : Prefix X (n+m)) :=
    W (frestrictLe₂ (π := fun _ ↦ X) (Nat.le_add_right n m) b)*g (last (n+m) b)
  let F (b : Prefix X n) := W b*(∫⁻ y, g y ∂(K^m) (last n b))
  have hf : Measurable f :=
    (hW.comp (measurable_frestrictLe₂ _)).mul (hg.comp (measurable_last _))
  have hF : Measurable F := hW.mul (hg.lintegral_kernel.comp (measurable_last _))
  change (∫⁻ a, f (frestrictLe (n+m) a) ∂law K x) =
    ∫⁻ a, F (frestrictLe n a) ∂law K x
  rw [← lintegral_map hf (measurable_frestrictLe _),
    ← lintegral_map hF (measurable_frestrictLe _), map_law_prefix, map_law_prefix]
  exact prefix_future K x n m hW hg

end BCCK.DiscreteGridConditional
