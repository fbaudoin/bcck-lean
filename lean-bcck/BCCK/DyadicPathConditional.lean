module
public import BCCK.DiscreteGridConditional
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Conditional transitions on continuous paths at deterministic times -/

@[expose] public section
open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicPathConditional
open DiscreteMarkovGrid (Prefix)
open DyadicGridLaw DyadicGridPairs DyadicClockApproximation DyadicPathMarginals

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem measurable_grid (n : ℕ) :
    Measurable (fun a : C(ℝ≥0,X) ↦ fun k ↦ a (clock n k)) :=
  Measurable.of_eval (fun k ↦ ContinuousMap.measurable_eval (clock n k))

/-- Exact transition from an entire measured grid prefix under the continuous path law. -/
theorem lintegral_grid_future (P : Measure C(ℝ≥0,X))
    (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X)
    (hgrid : ∀ n, P.map (fun a : C(ℝ≥0,X) ↦ fun k ↦ a (clock n k)) = gridLaw T x n)
    (n k j : ℕ) {W : Prefix X k → ℝ≥0∞} (hW : Measurable W)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, W (fun i ↦ a (clock n i))*g (a (clock n (k+j))) ∂P) =
      ∫⁻ a, W (fun i ↦ a (clock n i))*
        (∫⁻ y, g y ∂T (clock n j) (a (clock n k))) ∂P := by
  let F (a : ℕ → X) := W (frestrictLe k a)*g (a (k+j))
  let G (a : ℕ → X) := W (frestrictLe k a)*(∫⁻ y, g y ∂T (clock n j) (a k))
  have hF : Measurable F := (hW.comp (measurable_frestrictLe _)).mul (hg.comp (measurable_pi_apply _))
  have hG : Measurable G :=
    (hW.comp (measurable_frestrictLe _)).mul (hg.lintegral_kernel.comp (measurable_pi_apply _))
  change (∫⁻ a, F (fun k ↦ a (clock n k)) ∂P) = ∫⁻ a, G (fun k ↦ a (clock n k)) ∂P
  rw [← lintegral_map hF (measurable_grid n), ← lintegral_map hG (measurable_grid n), hgrid]
  have hpow : (T (mesh n))^j = T (clock n j) := transition_pow T hzero hcomp (mesh n) j
  have h := DiscreteGridConditional.lintegral_future (T (mesh n)) x k j hW hg
  rw [hpow] at h
  exact h

theorem clock_add (n k j : ℕ) : clock n (k+j) = clock n k + clock n j := by
  simp [clock, Nat.cast_add, add_mul]

/-- The future dyadic gap between the approximations converges to the actual time lag. -/
theorem tendsto_projected_gap (s u : ℝ≥0) :
    Tendsto (fun n ↦ clock n (index n (s+u) - index n s)) atTop (𝓝 u) := by
  have he (n : ℕ) : clock n (index n (s+u) - index n s) =
      clock n (index n (s+u)) - clock n (index n s) := by
    have hle := index_mono n (le_self_add (a := s) (b := u))
    conv_rhs => rw [← Nat.add_sub_of_le hle, clock_add]
    rw [add_tsub_cancel_left]
  simp_rw [he]
  simpa using (tendsto_projected_clock (s+u)).sub (tendsto_projected_clock s)

variable [SecondCountableTopology X]

/-- Every bounded continuous finite-valued nonnegative past weight can test the exact future
transition at all deterministic times. Only positive transition lags need regularity. -/
theorem lintegral_finite_past (P : Measure C(ℝ≥0,X)) [IsProbabilityMeasure P]
    (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X)
    (hgrid : ∀ n, P.map (fun a : C(ℝ≥0,X) ↦ fun k ↦ a (clock n k)) = gridLaw T x n)
    {s u : ℝ≥0} (hu : 0 < u) {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (hr : ∀ i, r i ≤ s)
    {W : (ι → X) → ℝ≥0∞} (hW : Continuous W) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hWb : ∀ v, W v ≤ D)
    {g : X → ℝ≥0∞} (hg : Continuous g) {B : ℝ≥0∞} (hB : B ≠ ⊤) (hgb : ∀ y, g y ≤ B)
    (htrans : ContinuousOn (fun v : ℝ≥0 × X ↦ ∫⁻ y, g y ∂T v.1 v.2) {v | 0 < v.1}) :
    (∫⁻ a, W (fun i ↦ a (r i))*g (a (s+u)) ∂P) =
      ∫⁻ a, W (fun i ↦ a (r i))*(∫⁻ y, g y ∂T u (a s)) ∂P := by
  let p (n : ℕ) (t : ℝ≥0) := clock n (index n t)
  let d (n : ℕ) := clock n (index n (s+u)-index n s)
  let Z (n : ℕ) (a : C(ℝ≥0,X)) := W (fun i ↦ a (p n (r i)))
  let A (a : C(ℝ≥0,X)) := W (fun i ↦ a (r i))
  let H (v : ℝ≥0 × X) := ∫⁻ z, g z ∂T v.1 v.2
  have hHb (v : ℝ≥0 × X) : H v ≤ B := by
    exact (lintegral_mono hgb).trans_eq (by simp)
  have heq n :
      (∫⁻ a, Z n a*g (a (p n (s+u))) ∂P) =
        ∫⁻ a, Z n a*H (d n,a (p n s)) ∂P := by
    let k := index n s
    let j := index n (s+u)-k
    have hk : k+j = index n (s+u) := Nat.add_sub_of_le (index_mono n (le_self_add (a := s) (b := u)))
    let ww : Prefix X k → ℝ≥0∞ :=
      fun b ↦ W (fun i ↦ b ⟨index n (r i),mem_Iic.mpr (index_mono n (hr i))⟩)
    have hww : Measurable ww := hW.measurable.comp (Measurable.of_eval (fun _ ↦ measurable_pi_apply _))
    have h := lintegral_grid_future P T hzero hcomp x hgrid n k j hww hg.measurable
    simpa only [hk, ww, p, H, Z, d] using h
  have hz (a : C(ℝ≥0,X)) : Tendsto (fun n ↦ Z n a) atTop (𝓝 (A a)) :=
    hW.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun i ↦
      a.continuous.continuousAt.tendsto.comp (tendsto_projected_clock (r i))))
  have hzm n : Measurable (Z n) :=
    hW.measurable.comp (Measurable.of_eval (fun i ↦ ContinuousMap.measurable_eval (p n (r i))))
  have hL : Tendsto (fun n ↦ ∫⁻ a, Z n a*g (a (p n (s+u))) ∂P) atTop
      (𝓝 (∫⁻ a, A a*g (a (s+u)) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ D*B)
      (fun n ↦ (hzm n).mul (hg.measurable.comp (ContinuousMap.measurable_eval (p n (s+u)))))
      (fun n ↦ Eventually.of_forall fun a ↦ mul_le_mul' (hWb _) (hgb _))
      (by simpa using ENNReal.mul_ne_top hD hB) ?_
    exact Eventually.of_forall fun a ↦ ENNReal.Tendsto.mul (hz a) (Or.inr (ne_top_of_le_ne_top hB (hgb _)))
      (hg.continuousAt.tendsto.comp
        (a.continuous.continuousAt.tendsto.comp (tendsto_projected_clock (s+u)))) (Or.inr (ne_top_of_le_ne_top hD (hWb _)))
  have hR : Tendsto (fun n ↦ ∫⁻ a, Z n a*H (d n,a (p n s)) ∂P) atTop
      (𝓝 (∫⁻ a, A a*H (u,a s) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ D*B)
      (fun n ↦ (hzm n).mul ((hg.measurable.lintegral_kernel (κ := T (d n))).comp (ContinuousMap.measurable_eval (p n s))))
      (fun n ↦ Eventually.of_forall fun a ↦ mul_le_mul' (hWb _) (hHb _))
      (by simpa using ENNReal.mul_ne_top hD hB) ?_
    refine Eventually.of_forall fun a ↦ ENNReal.Tendsto.mul (hz a) (Or.inr (ne_top_of_le_ne_top hB (hHb _))) ?_
      (Or.inr (ne_top_of_le_ne_top hD (hWb _)))
    have hc : ContinuousAt H (u,a s) :=
      (htrans (u,a s) hu).continuousAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hu)
    exact hc.tendsto.comp ((tendsto_projected_gap s u).prodMk_nhds
      (a.continuous.continuousAt.tendsto.comp (tendsto_projected_clock s)))
  simp_rw [heq] at hL
  exact tendsto_nhds_unique hL hR

end BCCK.DyadicPathConditional
