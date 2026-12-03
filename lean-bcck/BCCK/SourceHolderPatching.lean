module
public import BCCK.HolderExhaustion
public import BCCK.MetricKolmogorovPatching
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! # A single original-sample positive-time modification from the cylinder bounds -/
@[expose] public section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.SourceHolderPatching

open HolderExhaustion

/-- A jointly measurable cylinder piece can be read in the entire original product. -/
theorem extend_piece {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {A : Set T} (hA : MeasurableSet A) (Y : A → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) :
    ∃ Z : T → Ω → ℝ, Measurable (Function.uncurry Z) ∧ ∀ s : A, ∀ ω, Z s ω = Y s ω := by
  let f : A × Ω → T × Ω := Prod.map Subtype.val id
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe hA).prodMap MeasurableEmbedding.id
  obtain ⟨G,hG,he⟩ := hf.exists_measurable_extend hY (fun _ ↦ inferInstance)
  exact ⟨Function.curry G,hG,fun s ω ↦ congrFun he (s,ω)⟩

/-- The closed exhausting cylinders are measurable for the original Borel coordinates. -/
theorem cylinder_measurable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (o : X) (n : ℕ) : MeasurableSet (cylinder o n) := by
  have ht : Measurable (fun z : Domain X ↦ (z.1:ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hx : Continuous (fun z : Domain X ↦ dist z.2 o) := continuous_snd.dist continuous_const
  exact (measurableSet_le measurable_const ht).inter
    ((measurableSet_le ht measurable_const).inter
      (measurableSet_le hx.measurable measurable_const))

/-- A powered-sum estimate gives separate time and space powers, with no additional constant. -/
theorem split_powers (t x a b γ : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (t^a+x^b)^γ ≤ t^(a*γ)+x^(b*γ) := by
  rw [Real.rpow_mul ht,Real.rpow_mul hx]
  exact Real.rpow_add_le_add_rpow (Real.rpow_nonneg ht a) (Real.rpow_nonneg hx b) hγ hγ1

/-- A single patched process retains all strict local orders simultaneously on one full event. -/
theorem exists_modification {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω}
    (U : Domain X → Ω → ℝ) (o : X) (Lt Lx : ℝ) (hLt : 0 < Lt) (hLx : 0 < Lx)
    (pieces : ∀ n, ∃ Y : (cylinder o n) → Ω → ℝ,
      Measurable (Function.uncurry Y) ∧
      (∀ ω, Continuous (fun s ↦ Y s ω)) ∧ (∀ s, Y s =ᵐ[P] U s) ∧
      ∀ ω, ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : cylinder o n,
        |Y s ω-Y t ω| ≤ K*(|(s.val.1:ℝ)-(t.val.1:ℝ)| ^ (Lt*(fraction n)^2)
          + dist s.val.2 t.val.2^(Lx*(fraction n)^2))) :
    ∃ V : Domain X → Ω → ℝ, Measurable (Function.uncurry V) ∧ (∀ s, V s =ᵐ[P] U s) ∧
      ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ, 0 < δt → δt < Lt → 0 < δx → δx < Lx →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : Domain X, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
            dist s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)| ^ δt + dist s.2 t.2^δx) := by
  classical
  choose Y hYm hYc hYmod hYb using pieces
  choose Z hZm hZe using fun n ↦ extend_piece (cylinder_measurable o n) (Y n) (hYm n)
  have hZc (n) (ω) : ContinuousOn (fun s ↦ Z n s ω) (cylinder o n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hYc n ω).congr (fun s ↦ (hZe n s ω).symm)
  have hZmod : ∀ n s, s ∈ cylinder o n → Z n s =ᵐ[P] U s := by
    intro n s hs
    have he : Z n s =ᵐ[P] Y n ⟨s,hs⟩ := Filter.Eventually.of_forall (hZe n ⟨s,hs⟩)
    exact he.trans (hYmod n ⟨s,hs⟩)
  let V := MetricKolmogorovPatching.patch (cylinder o) (cover o) Z
  refine ⟨V,MetricKolmogorovPatching.measurable_patch (cylinder o) (cylinder_measurable o)
    (cover o) Z hZm,MetricKolmogorovPatching.patch_modification (cylinder o) (cover o) Z U hZmod,?_⟩
  filter_upwards [MetricKolmogorovPatching.ae_patch_agrees (cylinder o) (cover o) Z U
    (fun n ↦ Filter.Eventually.of_forall (hZc n)) hZmod] with ω hω
  constructor
  · rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨n,hn⟩ := (eventually_mem_interior o s).exists
    have h_in := isOpen_interior o n
    have hZat := ((hZc n ω).mono (interior_subset o n)).continuousAt (h_in.mem_nhds hn)
    exact hZat.congr (Filter.mem_of_superset (h_in.mem_nhds hn)
      (fun t ht ↦ (hω n t (interior_subset o n ht)).symm))
  · intro a b R ha x₀ δt δx hδt hδtL hδx hδxL
    obtain ⟨n,hn,htn,hxn⟩ := ((eventually_contains o x₀ a b R ha).and
      ((eventually_power_gt Lt δt hLt hδtL).and (eventually_power_gt Lx δx hLx hδxL))).exists
    obtain ⟨K,hK,hb⟩ := hYb n ω
    let Ct := (2*scale n)^(Lt*(fraction n)^2-δt)
    let Cx := (2*scale n)^(Lx*(fraction n)^2-δx)
    have hs0 := (scale_pos n).le
    have hCt : 0 ≤ Ct := Real.rpow_nonneg (by positivity) _
    have hCx : 0 ≤ Cx := Real.rpow_nonneg (by positivity) _
    refine ⟨K*(Ct+Cx),mul_nonneg hK (add_nonneg hCt hCx),?_⟩
    intro s t hsa hsb hsx hta htb htx
    have hs := hn s hsa hsb hsx
    have ht := hn t hta htb htx
    have htim : |(s.1:ℝ)-(t.1:ℝ)| ≤ 2*scale n := by
      have hs' := hs.2.1
      have ht' := ht.2.1
      exact abs_le.mpr ⟨by linarith [s.1.property,t.1.property],by linarith [s.1.property,t.1.property]⟩
    have hsp : dist s.2 t.2 ≤ 2*scale n := by
      have h := dist_triangle_right s.2 t.2 o
      have hs' := hs.2.2
      have ht' := ht.2.2
      linarith
    have hzs : Z n s ω = Y n ⟨s,hs⟩ ω := hZe n ⟨s,hs⟩ ω
    have hzt : Z n t ω = Y n ⟨t,ht⟩ ω := hZe n ⟨t,ht⟩ ω
    dsimp only [V]
    rw [hω n s hs,hω n t ht,hzs,hzt,mul_assoc]
    refine (hb ⟨s,hs⟩ ⟨t,ht⟩).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have h1 := ShiftedPowerWindow.lag_power_le _ _ _ _ htn.le (abs_nonneg _) htim hδt.le
    have h2 := ShiftedPowerWindow.lag_power_le _ _ _ _ hxn.le dist_nonneg hsp hδx.le
    refine (add_le_add h1 h2).trans ?_
    have h3 := mul_nonneg hCx (Real.rpow_nonneg (abs_nonneg ((s.1:ℝ)-(t.1:ℝ))) δt)
    have h4 := mul_nonneg hCt (Real.rpow_nonneg (dist_nonneg (x := s.2) (y := t.2)) δx)
    dsimp only [Ct,Cx] at h3 h4 ⊢
    nlinarith only [h3,h4]

end BCCK.SourceHolderPatching
