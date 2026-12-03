module

public import BCCK.ReverseHeatObservations
public import BCCK.ColoredHeatChainMeasure

/-! # Original spatial integrals for reverse-ordered heat cylinders -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction
noncomputable section
namespace BCCK.ReverseHeatChainIntegral
open HeatCylinderMarkov HeatCylinderTerminal ReverseHeatObservations

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (g : X →ᵇ ℝ)

def raw : {n : ℕ} → (Fin n → ℝ≥0) → ℝ≥0 → (Fin n → (X →ᵇ ℝ)) →
    X → (Fin n → X) → ℝ
  | 0, _, _, _, x, _ => g x
  | n+1, s, T, f, x, z =>
    (p ((T - s (Fin.last n) : ℝ≥0) : ℝ) x (z (Fin.last n)) * f (Fin.last n) (z (Fin.last n))) *
      raw (fun i : Fin n ↦ s i.castSucc) (s (Fin.last n)) (fun i : Fin n ↦ f i.castSucc)
        (z (Fin.last n)) (fun i : Fin n ↦ z i.castSucc)

variable [MeasurableSpace X] [BorelSpace X]
  (hm : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)

include hm in
theorem measurable_raw {n : ℕ} (s : Fin n → ℝ≥0) (T : ℝ≥0) (f : Fin n → (X →ᵇ ℝ)) :
    Measurable (fun q : X × (Fin n → X) ↦ raw p g s T f q.1 q.2) := by
  induction n generalizing T with
  | zero => exact g.continuous.measurable.comp measurable_fst
  | succ n ih =>
    let last : X × (Fin (n + 1) → X) → X := fun q ↦ q.2 (Fin.last n)
    have hl : Measurable last := (measurable_pi_apply (Fin.last n)).comp measurable_snd
    have ht : Measurable (fun q : X × (Fin (n + 1) → X) ↦ fun i : Fin n ↦ q.2 i.castSucc) :=
      measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hhead : Measurable (fun q : X × (Fin (n + 1) → X) ↦
        p ((T - s (Fin.last n) : ℝ≥0) : ℝ) q.1 (last q) * f (Fin.last n) (last q)) :=
      (hm.comp (measurable_const.prodMk (measurable_fst.prodMk hl))).mul
        ((f (Fin.last n)).continuous.measurable.comp hl)
    have htail := (ih (fun i ↦ s i.castSucc) (s (Fin.last n)) (fun i ↦ f i.castSucc)).comp
      (hl.prodMk ht)
    exact hhead.mul htail

include hn in
omit [MeasurableSpace X] [BorelSpace X] in
theorem raw_nonneg (hg : ∀ y, 0 ≤ g y) {n : ℕ} (s : Fin n → ℝ≥0) (T : ℝ≥0)
    (f : Fin n → (X →ᵇ ℝ)) (hf : ∀ i y, 0 ≤ f i y) (hmono : StrictMono s)
    (hT : ∀ i, s i < T) (x : X) (z : Fin n → X) : 0 ≤ raw p g s T f x z := by
  induction n generalizing T x with
  | zero => exact hg x
  | succ n ih =>
    have ht := NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr (hT (Fin.last n)))
    exact mul_nonneg (mul_nonneg (hn _ ht _ _) (hf _ _))
      (ih (fun i ↦ s i.castSucc) (s (Fin.last n)) (fun i ↦ f i.castSucc)
        (fun i ↦ hf i.castSucc) (fun _ _ h ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr h))
        (fun i ↦ hmono (Fin.castSucc_lt_last i)) _ _)

variable {Ω : Type*} [MeasurableSpace Ω] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ t, Measurable (B t))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)

local notation "M" => FiniteProductL2Tensor.tupleMeasure μ
local notation "Cyl" => backwardWith μ p P B hB hp hn hlaw g

include hm hn in
theorem integrable_and_integral (hg : ∀ y, 0 ≤ g y) {n : ℕ}
    (s : Fin n → ℝ≥0) (T : ℝ≥0) (f : Fin n → (X →ᵇ ℝ))
    (hf : ∀ i y, 0 ≤ f i y) (hmono : StrictMono s) (hT : ∀ i, s i < T) (x : X) :
    Integrable (raw p g s T f x) (M n) ∧
      (∫ y, raw p g s T f x y ∂M n) = Cyl (steps s T f) x := by
  induction n generalizing T x with
  | zero =>
    have : IsProbabilityMeasure (M 0) := FiniteProductL2Tensor.tupleMeasure_zero_probability μ
    exact ⟨integrable_const _, by simp [raw, steps, backwardWith]⟩
  | succ n ih =>
    let last := Fin.last n
    let a : Fin n → ℝ≥0 := fun i ↦ s i.castSucc
    let f' : Fin n → (X →ᵇ ℝ) := fun i ↦ f i.castSucc
    let h := T - s last
    have ht : 0 < h := tsub_pos_iff_lt.mpr (hT last)
    have ha : StrictMono a := fun _ _ h ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr h)
    have hb : ∀ i, a i < s last := fun i ↦ hmono (Fin.castSucc_lt_last i)
    have hff : ∀ i y, 0 ≤ f' i y := fun i ↦ hf i.castSucc
    have htail (y : X) := ih a (s last) f' hff ha hb y
    let J := ColoredHeatChainMeasure.splitLast (X := X) n
    let G : X × (Fin n → X) → ℝ :=
      fun q ↦ (p h x q.1 * f last q.1) * raw p g a (s last) f' q.1 q.2
    have hGm : Measurable G := by
      have hh : Measurable (fun q : X × (Fin n → X) ↦ p h x q.1) :=
        hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))
      exact (hh.mul ((f last).continuous.measurable.comp measurable_fst)).mul
        (measurable_raw p g hm a (s last) f')
    have hGn (q : X × (Fin n → X)) : 0 ≤ G q := mul_nonneg
      (mul_nonneg (hn h ht x q.1) (hf last q.1))
      (raw_nonneg p g hn hg a (s last) f' hff ha hb q.1 q.2)
    have hin (y : X) : Integrable (fun z ↦ G (y,z)) (M n) :=
      (htail y).1.const_mul (p h x y * f last y)
    have hinner (y : X) : (∫ z, G (y,z) ∂M n) =
        p h x y * (f last y * Cyl (steps a (s last) f') y) := by
      rw [show (fun z ↦ G (y,z)) =
        (fun z ↦ (p h x y * f last y) * raw p g a (s last) f' y z) from rfl,
        integral_const_mul, (htail y).2, mul_assoc]
    let b := f last * Cyl (steps a (s last) f')
    have hrow : Integrable (p h x) μ := HeatL2Operator.integrable_kernel_row μ (p h)
      (fun y ↦ HeatTransitionExpectation.row_mass μ (P y) (B h) (p h) y (hlaw h ht y)) x
    have hi : Integrable G (μ.prod (M n)) := by
      apply (integrable_prod_iff hGm.aestronglyMeasurable).mpr
      refine ⟨Eventually.of_forall hin, ?_⟩
      refine (hrow.bdd_mul b.continuous.measurable.aestronglyMeasurable
        (Eventually.of_forall b.norm_coe_le_norm)).congr ?_
      apply Eventually.of_forall
      intro y
      change b y * p h x y = _
      rw [mul_comm (b y)]
      change p h x y * (f last y * Cyl (steps a (s last) f') y) = _
      rw [← hinner]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z ↦ (Real.norm_of_nonneg (hGn (y,z))).symm)
    have he : raw p g s T f x = G ∘ J := by
      funext y
      simp only [Function.comp_apply, J, ColoredHeatChainMeasure.splitLast_apply,
        G, raw, last, h, a, f']
    have hMP := ColoredHeatChainMeasure.measurePreserving_splitLast μ n
    refine ⟨he ▸ hMP.integrable_comp_of_integrable hi, ?_⟩
    rw [he]
    change (∫ y, G (ColoredHeatChainMeasure.splitLast n y) ∂M (n+1)) = _
    rw [hMP.integral_comp' G, integral_prod _ hi]
    simp only [hinner, steps]
    rw [dite_eq_left (hT (Fin.last n))]
    exact (backwardWith_cons_eq μ p P B hB hp hn hlaw g (steps a (s last) f') ⟨h,ht⟩
      (f last) x).symm

end BCCK.ReverseHeatChainIntegral
