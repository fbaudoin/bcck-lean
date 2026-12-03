module

public import BCCK.OrderedWickExpectation
public import BCCK.FiniteSpatialHeatProduct

/-! # Original ordered path coefficients for arbitrary bounded continuous observables -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction
noncomputable section
namespace BCCK.WickObservationComparison

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  (β : ℝ) (T : ℝ≥0) (hT : 0 < T)
  (G : X → X → ℝ) (hG : ∀ y, Continuous (G y))
  (hn : ∀ y z, 0 ≤ G y z) (C : ℝ) (hu : ∀ y z, G y z ≤ C) (x : X)
  (hstart : ∀ᵐ ω ∂P x, B 0 ω = x)

local notation "M" => FiniteProductL2Tensor.tupleMeasure μ
local notation "I" => HeatInitialProfile.value μ p u₀
local notation "K" => HeatChaosKernel.kernel p I β
omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Ω] [SigmaFinite μ] [∀ x, IsProbabilityMeasure (P x)] in
def path (q : Ω × (ℝ × X)) : ℝ :=
  (Ioo 0 (T : ℝ)).indicator (fun t ↦ G q.2.2 (B ((T : ℝ)-t).toNNReal q.1)) q.2.1

local notation "F" => path B T G

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ]
  [∀ x, IsProbabilityMeasure (P x)] in
theorem path_coefficient (m : ℕ) (a : Fin m → ℝ) (y : Fin m → X) :
    (∫ ω, (u₀ (B T ω) * (m.factorial : ℝ)⁻¹) * ∏ i, β * F (ω,(a i,y i)) ∂P x) =
      (m.factorial : ℝ)⁻¹ * (β ^ m * ∫ ω, (∏ i, F (ω,(a i,y i))) * u₀ (B T ω) ∂P x) := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  dsimp only
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

include k hB hp hlaw hadapt hsmp h₀ hb h₀n hT hG hn hu hstart in
theorem sorted_eq (n : ℕ) (a : Fin (n+1) → ℝ) (y : Fin (n+1) → X)
    (ha : StrictMono a) (hcut : ∀ i, a i ∈ Ioo 0 (T : ℝ)) :
    (∫ ω, (u₀ (B T ω) * ((n+1).factorial : ℝ)⁻¹) * ∏ i, β * F (ω,(a i,y i)) ∂P x) =
      ∫ z, FiniteSpatialHeatProduct.kernel G (n+1) y z * K n a z T x ∂M (n+1) := by
  let aNN : Fin (n+1) → ℝ≥0 := fun i ↦ (a i).toNNReal
  have hcoe (i : Fin (n+1)) : (aNN i : ℝ) = a i := Real.coe_toNNReal _ (hcut i).1.le
  have hm : StrictMono aNN := by
    intro i j hij
    exact NNReal.coe_lt_coe.mp (by simpa only [hcoe] using ha hij)
  have hpos (i : Fin (n+1)) : 0 < aNN i :=
    NNReal.coe_pos.mp (by simpa only [hcoe] using (hcut i).1)
  have hterm (i : Fin (n+1)) : aNN i < T :=
    NNReal.coe_lt_coe.mp (by simpa only [hcoe] using (hcut i).2)
  have hsub (i : Fin (n+1)) : ((T : ℝ) - a i).toNNReal = T - aNN i := by
    rw [← hcoe i, ← NNReal.coe_sub (hterm i).le, Real.toNNReal_coe]
  let f (i : Fin (n+1)) : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (G (y i)) (hG (y i)) C (fun z ↦ by rw [Real.norm_of_nonneg (hn _ _)]; exact hu _ _)
  have hf (i : Fin (n+1)) (z : X) : 0 ≤ f i z := hn _ _
  have hpath (ω : Ω) (i : Fin (n+1)) : F (ω,(a i,y i)) = f i (B (T - aNN i) ω) := by
    change (Ioo 0 (T : ℝ)).indicator _ (a i) = _
    rw [indicator_of_mem (hcut i), hsub]
    rfl
  have hsort : Tuple.sort a = 1 :=
    (HeatChaosKernel.permutation_eq_sort a 1 (by simpa using ha)).symm
  have hkernel (z : Fin (n+1) → X) : K n a z T x =
      ((n+1).factorial : ℝ)⁻¹ *
        WhiteHeatChainRecursion.chain p I β (n+1) (fun i ↦ (a i,z i)) T x := by
    rw [HeatChaosKernel.kernel_sorted, hsort, WhiteHeatChainRecursion.chain_eq_ordered]
    rfl
  have he := OrderedWickExpectation.expectation_eq_chain p μ k P B hB hp hlaw
    ℱ hadapt hsmp u₀ h₀ hb h₀n β aNN T hT f hf hm hpos hterm x hstart
  rw [path_coefficient P B u₀ β T G x]
  simp_rw [hpath]
  rw [he, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp_rw [hcoe, hkernel]
  change _ * ((∏ i, G (y i) (z i)) * _) = (∏ i, G (y i) (z i)) * (_ * _)
  ring

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem right_reindex (n : ℕ) (a : Fin (n+1) → ℝ) (y : Fin (n+1) → X)
    (q : Equiv.Perm (Fin (n+1))) :
    (∫ z, FiniteSpatialHeatProduct.kernel G (n+1) (y ∘ q) z *
        K n (a ∘ q) z T x ∂M (n+1)) =
      ∫ z, FiniteSpatialHeatProduct.kernel G (n+1) y z * K n a z T x ∂M (n+1) := by
  let integrand : (Fin (n+1) → X) → ℝ :=
    fun z ↦ FiniteSpatialHeatProduct.kernel G (n+1) (y ∘ q) z * K n (a ∘ q) z T x
  have he := (FiniteProductL2Tensor.measurePreserving_permutation μ q.symm).integral_comp' integrand
  refine he.symm.trans (integral_congr_ae (Eventually.of_forall (fun z ↦ ?_)))
  dsimp only
  rw [FiniteProductL2Tensor.coordinatePermutation_apply]
  simp only [Equiv.symm_symm, integrand, HeatChaosKernel.kernel_permutation, FiniteSpatialHeatProduct.kernel]
  congr 1
  exact Equiv.prod_comp q (fun i ↦ G (y i) (z i))

include k hB hp hlaw hadapt hsmp h₀ hb h₀n hT hG hn hu hstart in
theorem eq_of_injective (n : ℕ) (a : Fin (n+1) → ℝ) (y : Fin (n+1) → X)
    (ha : Function.Injective a) :
    (∫ ω, (u₀ (B T ω) * ((n+1).factorial : ℝ)⁻¹) * ∏ i, β * F (ω,(a i,y i)) ∂P x) =
      ∫ z, FiniteSpatialHeatProduct.kernel G (n+1) y z * K n a z T x ∂M (n+1) := by
  by_cases hc : ∀ i, a i ∈ Ioo 0 (T : ℝ)
  · let q := Tuple.sort a
    have hmono : StrictMono (a ∘ q) := (Tuple.monotone_sort a).strictMono_of_injective
      (ha.comp q.injective)
    rw [← right_reindex μ p u₀ β T G x n a y q]
    rw [← sorted_eq μ p k P B hB hp hlaw ℱ hadapt hsmp u₀ h₀ hb h₀n β T hT G hG hn C hu x
      hstart n (a ∘ q) (y ∘ q) hmono (fun i ↦ hc (q i))]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    exact congrArg ((u₀ (B T ω) * ((n+1).factorial : ℝ)⁻¹) * ·)
      (Equiv.prod_comp q (fun i ↦ β * F (ω,(a i,y i)))).symm
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    have hraw (ω : Ω) : F (ω,(a i,y i)) = 0 := by
      change (Ioo 0 (T : ℝ)).indicator _ (a i) = _
      exact indicator_of_notMem hi _
    have hprod (ω : Ω) : (∏ j, β * F (ω,(a j,y j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hraw, mul_zero])
    simp only [hprod, mul_zero, integral_zero,
      HeatChaosKernel.kernel_eq_zero_of_outside p I β n a _ T x i hi]

end BCCK.WickObservationComparison
