module
public import BCCK.CovarianceDominatedConvergence
public import Mathlib.MeasureTheory.PiSystem

/-! # Generated-set density in the original full covariance norm

On a genuinely admissible cutoff, a pi-system argument places all measurable
indicator transforms in any closed subspace containing the generator transforms.
Actual bounded simple approximations and exhaustive admissible cutoffs then
place every full admissible signed-potential transform in that subspace.
Product-kernel identities and admissibility of rectangular cutoffs remain
separate application obligations; no target density is postulated.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.GeneratedCovarianceDensity
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (B : Set X) (hB : MeasurableSet B)
  (hadm : AdmissibleTests.Admissible μ K (B.indicator (fun _ ↦ (1 : ℝ))))

/-- The genuine full-class test of a measurable indicator inside an admissible cutoff. -/
def indicatorTest (s : Set X) (hs : MeasurableSet s) : AdmissibleTests.space μ hK := by
  refine ⟨(s ∩ B).indicator (fun _ ↦ (1 : ℝ)),
    AdmissibleTests.admissible_of_abs_le μ
      (measurable_const.indicator (hs.inter hB)) hadm ?_⟩
  intro x
  by_cases hxs : x ∈ s <;> by_cases hxb : x ∈ B <;> simp [hxs,hxb]

local notation "T" => indicatorTest μ hK B hB hadm

/-- The empty cutoff indicator is the actual zero test. -/
theorem indicatorTest_empty : T ∅ MeasurableSet.empty = 0 := by
  apply Subtype.ext
  funext x
  simp [indicatorTest]

/-- Relative complements retain the exact full-test subtraction identity. -/
theorem indicatorTest_compl (s : Set X) (hs : MeasurableSet s) :
    T sᶜ hs.compl = T univ MeasurableSet.univ - T s hs := by
  apply Subtype.ext
  funext x
  by_cases hxs : x ∈ s <;> by_cases hxb : x ∈ B <;> simp [indicatorTest,hxs,hxb]

/-- Disjoint unions retain the actual full-test addition identity. -/
theorem indicatorTest_disjoint_union (s t : Set X)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hdis : Disjoint s t) :
    T (s ∪ t) (hs.union ht) = T s hs + T t ht := by
  apply Subtype.ext
  funext x
  have hd : ¬(x ∈ s ∧ x ∈ t) := fun hx ↦ disjoint_left.mp hdis hx.1 hx.2
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;>
    by_cases hxb : x ∈ B <;> simp_all [indicatorTest]

/-- Increasing indicators converge in the genuine original covariance transform norm. -/
theorem transform_indicator_monotone (s : ℕ → Set X)
    (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s) :
    Tendsto (fun n ↦ AdmissiblePotential.transform μ hK (T (s n) (hs n))) atTop
      (𝓝 (AdmissiblePotential.transform μ hK (T (⋃ n, s n) (MeasurableSet.iUnion hs)))) := by
  let f : ℕ → X → ℝ := fun n x ↦
    (s n ∩ B).indicator (fun _ ↦ (1 : ℝ)) x -
      ((⋃ n, s n) ∩ B).indicator (fun _ ↦ (1 : ℝ)) x
  have hf n : Measurable (f n) :=
    (measurable_const.indicator ((hs n).inter hB)).sub
      (measurable_const.indicator ((MeasurableSet.iUnion hs).inter hB))
  have hb n x : |f n x| ≤ |B.indicator (fun _ ↦ (1 : ℝ)) x| := by
    by_cases hxn : x ∈ s n <;> by_cases hxu : x ∈ ⋃ n, s n <;>
      by_cases hxb : x ∈ B <;> simp [f,hxn,hxu,hxb]
  have hl x : Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases hxu : x ∈ ⋃ n, s n
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxu
      filter_upwards [eventually_ge_atTop i] with n hn
      have hxn := hmono hn hi
      by_cases hxb : x ∈ B <;> simp [f,hxn,hxu,hxb]
    · exact Filter.Eventually.of_forall (fun n ↦ by
        have hxn : x ∉ s n := fun hx ↦ hxu (mem_iUnion.mpr ⟨n,hx⟩)
        by_cases hxb : x ∈ B <;> simp [f,hxn,hxu,hxb])
  have ht := CovarianceDominatedConvergence.transform_tendsto_zero μ hK f hf hadm hb hl
  have he n : AdmissiblePotential.transform μ hK
      ⟨f n, AdmissibleTests.admissible_of_abs_le μ (hf n) hadm (hb n)⟩ =
      AdmissiblePotential.transform μ hK (T (s n) (hs n)) -
        AdmissiblePotential.transform μ hK (T (⋃ n, s n) (MeasurableSet.iUnion hs)) := by
    rw [← map_sub]
    congr 1
  simp only [he] at ht
  exact tendsto_sub_nhds_zero_iff.mp ht
/-- Generator transforms determine every measurable indicator inside the admissible cutoff. -/
theorem indicator_inter_mem_of_generateFrom (M : Submodule ℝ (Lp ℝ 2 μ))
    (hclosed : IsClosed (M : Set (Lp ℝ 2 μ))) (G : Set (Set X))
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom G) (hpi : IsPiSystem G)
    (hwhole : AdmissiblePotential.transform μ hK (T univ MeasurableSet.univ) ∈ M)
    (hbasic : ∀ s, s ∈ G → ∀ hs : MeasurableSet s,
      AdmissiblePotential.transform μ hK (T s hs) ∈ M) :
    ∀ s, ∀ hs : MeasurableSet s, AdmissiblePotential.transform μ hK (T s hs) ∈ M := by
  refine MeasurableSpace.induction_on_inter
    (C := fun s hs ↦ AdmissiblePotential.transform μ hK (T s hs) ∈ M) hgen hpi ?_ ?_ ?_ ?_
  · rw [indicatorTest_empty, map_zero]
    exact M.zero_mem
  · intro s hs
    exact hbasic s hs _
  · intro s hs hmem
    rw [indicatorTest_compl μ hK B hB hadm s hs, map_sub]
    exact M.sub_mem hwhole hmem
  · intro f hdis hf hmem
    have hacc : ∀ n, AdmissiblePotential.transform μ hK
        (T (accumulate f n) (MeasurableSet.iUnion fun i ↦
          MeasurableSet.iUnion fun _ ↦ hf i)) ∈ M := by
      intro n
      induction n with
      | zero => simpa only [accumulate_zero_nat] using hmem 0
      | succ n ih =>
        have hd : Disjoint (accumulate f n) (f (n+1)) := by
          apply disjoint_left.mpr
          intro x hx hnext
          obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
          exact disjoint_left.mp (hdis (Nat.ne_of_lt (Nat.lt_succ_of_le hi))) hxi hnext
        have he := indicatorTest_disjoint_union μ hK B hB hadm
          (accumulate f n) (f (n+1))
          (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hf i) (hf (n+1)) hd
        have hm := M.add_mem ih (hmem (n+1))
        rw [← map_add, ← he] at hm
        simpa only [accumulate_succ] using hm
    have ht := transform_indicator_monotone μ hK B hB hadm (accumulate f)
      (fun n ↦ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hf i)
      monotone_accumulate
    have hm := hclosed.mem_of_tendsto ht (Filter.Eventually.of_forall hacc)
    have he : T (⋃ n, accumulate f n) (MeasurableSet.iUnion fun n ↦
        MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hf i) =
        T (⋃ n, f n) (MeasurableSet.iUnion hf) := by
      apply Subtype.ext
      funext x
      simp only [indicatorTest, iUnion_accumulate]
    rw [he] at hm
    exact hm
/-- The actual finite full-test sum representing a simple function on the cutoff. -/
def simpleTest (f : SimpleFunc X ℝ) : AdmissibleTests.space μ hK :=
  ∑ v ∈ f.range, v • T (f ⁻¹' {v}) (f.measurableSet_fiber v)

/-- The finite original-test sum has precisely the literal restricted simple representative. -/
theorem simpleTest_apply (f : SimpleFunc X ℝ) (x : X) :
    (simpleTest μ hK B hB hadm f : X → ℝ) x = B.indicator f x := by
  classical
  change (AdmissibleTests.space μ hK).subtype
    (∑ v ∈ f.range, v • T (f ⁻¹' {v}) (f.measurableSet_fiber v)) x = _
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Submodule.subtype_apply, indicatorTest]
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx]
    rw [Finset.sum_eq_single (f x)]
    · simp [hx]
    · intro v hv hne
      simp [hne.symm]
    · exact fun hn ↦ (hn (f.mem_range_self x)).elim
  · simp [hx]

/-- All finite original simple-test transforms follow from indicator membership. -/
theorem transform_simpleTest_mem (M : Submodule ℝ (Lp ℝ 2 μ))
    (hind : ∀ s, ∀ hs : MeasurableSet s, AdmissiblePotential.transform μ hK (T s hs) ∈ M)
    (f : SimpleFunc X ℝ) :
    AdmissiblePotential.transform μ hK (simpleTest μ hK B hB hadm f) ∈ M := by
  classical
  rw [simpleTest, map_sum]
  exact M.sum_mem (fun v hv ↦ by
    rw [map_smul]
    exact M.smul_mem v (hind _ _))
/-- Genuine bounded simple approximation gives every bounded cutoff-supported test. -/
theorem transform_bounded_mem (M : Submodule ℝ (Lp ℝ 2 μ))
    (hclosed : IsClosed (M : Set (Lp ℝ 2 μ)))
    (hind : ∀ s, ∀ hs : MeasurableSet s, AdmissiblePotential.transform μ hK (T s hs) ∈ M)
    (f : AdmissibleTests.space μ hK) (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ x, |(f : X → ℝ) x| ≤ c)
    (hsupport : ∀ x, x ∉ B → (f : X → ℝ) x = 0) :
    AdmissiblePotential.transform μ hK f ∈ M := by
  let hf := f.property.1.stronglyMeasurable
  let sf : ℕ → SimpleFunc X ℝ := hf.approxBounded c
  let g : X → ℝ := (2*c) • B.indicator (fun _ ↦ (1 : ℝ))
  have hg : AdmissibleTests.Admissible μ K g := (AdmissibleTests.space μ hK).smul_mem (2*c) hadm
  let e : ℕ → X → ℝ := fun n x ↦
    (simpleTest μ hK B hB hadm (sf n) : X → ℝ) x - (f : X → ℝ) x
  have he n : Measurable (e n) :=
    (simpleTest μ hK B hB hadm (sf n)).property.1.sub f.property.1
  have heb n x : |e n x| ≤ |g x| := by
    rw [show e n x = B.indicator (sf n) x - (f : X → ℝ) x from
      congrArg (fun a : ℝ ↦ a - (f : X → ℝ) x) (simpleTest_apply μ hK B hB hadm (sf n) x)]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have ha : |sf n x| ≤ c := by
        simpa only [Real.norm_eq_abs] using hf.norm_approxBounded_le hc n x
      calc
        |sf n x - (f : X → ℝ) x| ≤ |sf n x| + |(f : X → ℝ) x| := abs_sub _ _
        _ ≤ c+c := add_le_add ha (hbound x)
        _ = |g x| := by
          simp only [g, Pi.smul_apply, smul_eq_mul, indicator_of_mem hx, mul_one]
          rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc)]
          ring
    · simp [hsupport x hx, g, hx]
  have hel x : Tendsto (fun n ↦ e n x) atTop (𝓝 0) := by
    by_cases hx : x ∈ B
    · have hl := hf.tendsto_approxBounded_of_norm_le
        (x := x) (by simpa only [Real.norm_eq_abs] using hbound x)
      have hs : (fun n ↦ e n x) = fun n ↦ sf n x - (f : X → ℝ) x := by
        funext n
        simp only [e, simpleTest_apply, indicator_of_mem hx]
      rw [hs]
      simpa only [sub_self] using hl.sub_const ((f : X → ℝ) x)
    · have hs : (fun n ↦ e n x) = fun _ ↦ (0 : ℝ) := by
        funext n
        simp only [e, simpleTest_apply, indicator_of_notMem hx, hsupport x hx, sub_self]
      rw [hs]
      exact tendsto_const_nhds
  have ht := CovarianceDominatedConvergence.transform_tendsto_zero μ hK e he hg heb hel
  have hEq n : AdmissiblePotential.transform μ hK
      ⟨e n, AdmissibleTests.admissible_of_abs_le μ (he n) hg (heb n)⟩ =
      AdmissiblePotential.transform μ hK (simpleTest μ hK B hB hadm (sf n)) -
        AdmissiblePotential.transform μ hK f := by
    rw [← map_sub]
    congr 1
  simp only [hEq] at ht
  exact hclosed.mem_of_tendsto (tendsto_sub_nhds_zero_iff.mp ht)
    (Filter.Eventually.of_forall (fun n ↦ transform_simpleTest_mem μ hK B hB hadm M hind (sf n)))
/-- Exhaustive admissible cutoffs give every original full admissible transform. -/
theorem transform_mem_of_generateFrom_cutoffs (M : Submodule ℝ (Lp ℝ 2 μ))
    (hclosed : IsClosed (M : Set (Lp ℝ 2 μ))) (G : Set (Set X))
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom G) (hpi : IsPiSystem G)
    (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    (hadmE : ∀ n, AdmissibleTests.Admissible μ K ((E n).indicator (fun _ ↦ (1 : ℝ))))
    (hexhaust : ∀ x, ∀ᶠ n in atTop, x ∈ E n)
    (hwhole : ∀ n, AdmissiblePotential.transform μ hK
      (indicatorTest μ hK (E n) (hE n) (hadmE n) univ MeasurableSet.univ) ∈ M)
    (hbasic : ∀ n s, s ∈ G → ∀ hs : MeasurableSet s,
      AdmissiblePotential.transform μ hK
        (indicatorTest μ hK (E n) (hE n) (hadmE n) s hs) ∈ M)
    (f : AdmissibleTests.space μ hK) : AdmissiblePotential.transform μ hK f ∈ M := by
  let A : ℕ → Set X := fun n ↦ E n ∩ {x | |(f : X → ℝ) x| ≤ (n : ℝ)}
  have hA n : MeasurableSet (A n) :=
    (hE n).inter (measurableSet_le f.property.1.norm measurable_const)
  have hcover x : ∀ᶠ n in atTop, x ∈ A n := by
    obtain ⟨N,hN⟩ := exists_nat_ge |(f : X → ℝ) x|
    filter_upwards [hexhaust x, eventually_ge_atTop N] with n hn hNn
    exact ⟨hn,hN.trans (by exact_mod_cast hNn)⟩
  let g : ℕ → AdmissibleTests.space μ hK := fun n ↦
    ⟨(A n).indicator (f : X → ℝ), AdmissibleTests.admissible_of_abs_le μ
      (f.property.1.indicator (hA n)) f.property (by
        intro x
        by_cases hx : x ∈ A n <;> simp [hx])⟩
  have hg n : AdmissiblePotential.transform μ hK (g n) ∈ M := by
    apply transform_bounded_mem μ hK (E n) (hE n) (hadmE n) M hclosed
      (indicator_inter_mem_of_generateFrom μ hK (E n) (hE n) (hadmE n)
        M hclosed G hgen hpi (hwhole n) (hbasic n)) (g n) (n : ℝ) (Nat.cast_nonneg n)
    · intro x
      change |(A n).indicator (f : X → ℝ) x| ≤ (n : ℝ)
      by_cases hx : x ∈ A n
      · rw [indicator_of_mem hx]
        exact hx.2
      · simp only [indicator_of_notMem hx, abs_zero, Nat.cast_nonneg]
    · intro x hx
      change (A n).indicator (f : X → ℝ) x = 0
      exact indicator_of_notMem (show x ∉ A n from fun ha ↦ hx ha.1) _
  have ht := (AdmissibleApproximation.transform_remainder_tendsto μ hK A hA hcover f).const_sub
    (AdmissiblePotential.transform μ hK f)
  simp only [sub_zero] at ht
  have he n : AdmissiblePotential.transform μ hK f -
      AdmissiblePotential.transform μ hK
        ⟨AdmissibleApproximation.remainder (A n) f,
          AdmissibleApproximation.admissible_remainder μ (A n) (hA n) f.property⟩ =
      AdmissiblePotential.transform μ hK (g n) := by
    rw [← map_sub]
    congr 1
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ A n <;> simp [g,AdmissibleApproximation.remainder,hx]
  simp only [he] at ht
  exact hclosed.mem_of_tendsto ht (Filter.Eventually.of_forall hg)
end BCCK.GeneratedCovarianceDensity
