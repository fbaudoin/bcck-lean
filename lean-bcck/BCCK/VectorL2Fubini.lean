module
public import BCCK.NestedL2Equivalence
public import PAM.L2Fubini

/-! # Genuine vector-valued L² Fubini on original sigma-finite measures

The existing actual uncurrying isometry is proved onto by original finite
rectangle density. No separability of the Hilbert target or ambient L² is
assumed. This supplies the original time/sample integrand comparison.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal
noncomputable section
namespace BCCK.VectorL2Fubini
variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (ν : Measure A) (μ : Measure B) [SigmaFinite ν] [SigmaFinite μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Actual uncurrying retains every literal original finite-measure vector rectangle. -/
theorem uncurry_rectangle {s : Set A} {t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hν : ν s ≠ ∞) (hμ : μ t ≠ ∞) (v : E) :
    PAM.L2Fubini.uncurry ν μ (indicatorConstLp 2 hs hν (indicatorConstLp 2 ht hμ v)) =
      indicatorConstLp 2 (hs.prod ht) (by
        rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hν hμ) v := by
  rw [← PAM.ScalarTensorLp.row_indicator ν hs hν, PAM.L2Fubini.uncurry_row]
  apply Lp.ext
  filter_upwards [PAM.L2Fubini.row_ae_eq ν μ (indicatorConstLp 2 ht hμ v)
      (indicatorConstLp 2 hs hν (1 : ℝ)),
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hν) (c := (1 : ℝ))),
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hμ) (c := v)),
    indicatorConstLp_coeFn (p := 2) (hs := hs.prod ht)
      (hμs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hν hμ) (c := v)]
      with q hq hleft hright hrect
  simp only [Function.comp_apply] at hleft hright
  rw [hq, hleft, hright, hrect]
  by_cases ha : q.1 ∈ s <;> by_cases hb : q.2 ∈ t <;> simp [ha, hb]

/-- Original product rectangle density proves actual vector-valued uncurrying onto. -/
theorem surjective : Function.Surjective (PAM.L2Fubini.uncurry (E := E) ν μ) := by
  let M := (PAM.L2Fubini.uncurry (E := E) ν μ).toLinearMap.range
  have hc : IsClosed (M : Set (Lp E 2 (ν.prod μ))) :=
    (PAM.L2Fubini.uncurry (E := E) ν μ).isometry.isUniformInducing.isComplete_range.isClosed
  let S := NestedL2Equivalence.cutoff ν μ
  have hS n : MeasurableSet (S n) :=
    (measurableSet_spanningSets ν n).prod (measurableSet_spanningSets μ n)
  have hfin n : (ν.prod μ) (S n) ≠ ∞ := by
    change (ν.prod μ) (spanningSets ν n ×ˢ spanningSets μ n) ≠ ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_spanningSets_lt_top ν n).ne (measure_spanningSets_lt_top μ n).ne
  have hmono : Monotone S := fun _ _ hij ↦
    Set.prod_mono (monotone_spanningSets ν hij) (monotone_spanningSets μ hij)
  have hcover : (ν.prod μ) (⋃ n, S n)ᶜ = 0 := by
    have hu : (⋃ n, S n) = univ := by
      apply Set.eq_univ_of_forall
      intro q
      refine mem_iUnion.mpr ⟨max (spanningSetsIndex ν q.1) (spanningSetsIndex μ q.2), ?_⟩
      exact ⟨mem_spanningSets_of_index_le ν q.1 (le_max_left _ _),
        mem_spanningSets_of_index_le μ q.2 (le_max_right _ _)⟩
    rw [hu, compl_univ, measure_empty]
  have hrect {s : Set A} {t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hν : ν s ≠ ∞) (hμ : μ t ≠ ∞) (v : E) :
      indicatorConstLp 2 (hs.prod ht)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hν hμ) v ∈ M :=
    ⟨indicatorConstLp 2 hs hν (indicatorConstLp 2 ht hμ v), uncurry_rectangle ν μ hs ht hν hμ v⟩
  have hm : M = ⊤ := by
    apply GeneratedL2Density.eq_top_of_generateFrom_cutoffs M hc _
      generateFrom_prod.symm isPiSystem_prod S hS hmono hfin hcover
    · intro n v
      exact hrect (measurableSet_spanningSets ν n) (measurableSet_spanningSets μ n)
        (measure_spanningSets_lt_top ν n).ne (measure_spanningSets_lt_top μ n).ne v
    · intro n v s hs
      rcases hs with ⟨a, ha, b, hb, rfl⟩
      have he : (a ×ˢ b) ∩ S n =
          (a ∩ spanningSets ν n) ×ˢ (b ∩ spanningSets μ n) := by ext q; simp [S, NestedL2Equivalence.cutoff]; tauto
      have h := hrect (ha.inter (measurableSet_spanningSets ν n))
        (hb.inter (measurableSet_spanningSets μ n))
        (ne_top_of_le_ne_top (measure_spanningSets_lt_top ν n).ne (measure_mono inter_subset_right))
        (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono inter_subset_right)) v
      convert h using 1; simp only [he]
  intro f
  have hf : f ∈ M := by rw [hm]; exact Submodule.mem_top
  exact hf

/-- The canonical original-measure vector-valued nested/product L² equivalence. -/
def equivalence : Lp (Lp E 2 μ) 2 ν ≃ₗᵢ[ℝ] Lp E 2 (ν.prod μ) :=
  LinearIsometryEquiv.ofSurjective (PAM.L2Fubini.uncurry ν μ) (surjective ν μ)

end BCCK.VectorL2Fubini
