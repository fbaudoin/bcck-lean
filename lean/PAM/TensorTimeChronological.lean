module

public import PAM.TensorTimePermutation
public import PAM.PicardLiteralKernel
public import PAM.OrderedWienerChronologicalDensity
public import PAM.OrderedWienerRows
public import PAM.PicardLiteralTensor

/-!
# Recovering chronological tensors from their symmetric averages

Actual product-time support and proved chronological symmetric density provide
an independently deterministic bridge. No covariance estimate is required.
-/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace PAM.TensorTimeChronological
universe u
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Measurable restriction on actual L² classes with unchanged ambient measure. -/
def restrict (ν : Measure A) (s : Set A) (hs : MeasurableSet s) : Lp E 2 ν →L[ℝ] Lp E 2 ν :=
  ({
      toFun f := ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
      map_add' f g := by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f))
            (((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator g))]
          with x hx hf hg hadd hsum
        simp only [Pi.add_apply] at hsum hadd
        rw [hsum, hf, hg, hx]
        by_cases h : x ∈ s
        · simp only [Set.indicator_of_mem h]
          exact hadd
        · simp only [Set.indicator_of_notMem h, zero_add]
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f))]
          with x hx hf hsmul hsum
        change _ = (c • ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp _) x
        simp only [Pi.smul_apply] at hsum hsmul
        rw [hsum, hf, hx]
        by_cases h : x ∈ s <;> simp [h, hsmul] } : Lp E 2 ν →ₗ[ℝ] Lp E 2 ν).mkContinuous
    1 (fun f ↦ by
      change ‖((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)‖ ≤
        1 * ‖f‖
      simp only [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp] with x hx
      rw [hx]
      exact norm_indicator_le_norm_self _ _)

/-- Literal a.e. representative of measurable restriction. -/
theorem restrict_ae_eq (ν : Measure A) (s : Set A) (hs : MeasurableSet s) (f : Lp E 2 ν) :
    restrict ν s hs f =ᵐ[ν] s.indicator f :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp

variable (S : Type u) [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Strict chronological support without a terminal horizon. -/
def chamber (n : ℕ) : Set (Fin n → ℝ≥0) := {s | StrictMono s}

/-- The chronological chamber is Borel. -/
theorem measurableSet_chamber (n : ℕ) : MeasurableSet (chamber n) := by
  change MeasurableSet {s : Fin n → ℝ≥0 | ∀ i j, i < j → s i < s j}
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter
    (fun i ↦ MeasurableSet.iInter (fun j ↦
    MeasurableSet.iInter (fun (_h : i < j) ↦
      (isOpen_lt (show Continuous (fun s : Fin n → ℝ≥0 ↦ s i) from continuous_apply i)
        (show Continuous (fun s : Fin n → ℝ≥0 ↦ s j) from continuous_apply j)).measurableSet)))

/-- Restriction to the actual strict chronological chamber. -/
def cut (n : ℕ) :
    Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n) →L[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n) :=
  restrict (TensorTimePower.timePi n) (chamber n) (measurableSet_chamber n)

/-- Closed space of actual kernels supported chronologically. -/
def supported (n : ℕ) : Submodule ℝ
    (Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n)) :=
  LinearMap.ker ((cut S n).toLinearMap - LinearMap.id)

/-- Chronological support is closed in product-time L². -/
theorem isClosed_supported (n : ℕ) :
    IsClosed (supported S n :
      Set (Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n))) := by
  change IsClosed {f | cut S n f - f = 0}
  simpa only [sub_eq_zero, id_eq] using isClosed_eq (cut S n).continuous continuous_id

/-- Chronological support is precisely a.e. vanishing outside the chamber. -/
theorem mem_supported_iff (n : ℕ)
    (f : Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n)) :
    f ∈ supported S n ↔ ∀ᵐ s ∂TensorTimePower.timePi n, ¬ StrictMono s → f s = 0 := by
  change cut S n f - f = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro hf
    have h := restrict_ae_eq (TensorTimePower.timePi n) (chamber n)
      (measurableSet_chamber n) f
    change cut S n f =ᵐ[_] _ at h
    rw [hf] at h
    filter_upwards [h] with s hs hnot
    exact hs.trans (Set.indicator_of_notMem hnot _)
  · intro hf
    apply Lp.ext
    filter_upwards [restrict_ae_eq (TensorTimePower.timePi n) (chamber n)
      (measurableSet_chamber n) f, hf] with s hs hzero
    change cut S n f s = _ at hs
    rw [hs]
    by_cases hm : StrictMono s
    · exact Set.indicator_of_mem hm _
    · rw [Set.indicator_of_notMem hm, hzero hm]

/-- A chronological kernel is recovered from its symmetric average by restriction
and exactly one factorial, including order zero. -/
theorem cut_average (n : ℕ)
    (f : Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n))
    (hf : f ∈ supported S n) :
    cut S n (TensorTimePermutation.average S n f) = (Nat.factorial n : ℝ)⁻¹ • f := by
  classical
  have hz := (mem_supported_iff S n f).mp hf
  have hp : ∀ᵐ s ∂TensorTimePower.timePi n, ∀ p : Equiv.Perm (Fin n),
      ¬ StrictMono (s ∘ p.symm) → f (s ∘ p.symm) = 0 :=
    ae_all_iff.mpr (fun p ↦ by
      simpa only [TensorTimePermutation.timePerm_apply] using
        (TensorTimePermutation.measurePreserving_timePerm p).quasiMeasurePreserving.ae hz)
  apply Lp.ext
  filter_upwards [restrict_ae_eq (TensorTimePower.timePi n) (chamber n)
      (measurableSet_chamber n) (TensorTimePermutation.average S n f),
    TensorTimePermutation.average_ae_eq S n f, hp, hz,
    Lp.coeFn_smul (Nat.factorial n : ℝ)⁻¹ f] with s hs ha hp hz hsmul
  change cut S n (TensorTimePermutation.average S n f) s = _ at hs
  simp only [Pi.smul_apply] at hsmul
  rw [hs, hsmul]
  by_cases hm : StrictMono s
  · rw [Set.indicator_of_mem hm, ha]
    congr 1
    rw [Finset.sum_eq_single 1]
    · change OrderedWienerTensor.permute S 1 (f s) = f s
      exact OrderedWienerTensor.permute_one S (f s)
    · intro p _ hne
      have hnot : ¬ StrictMono (s ∘ p.symm) := by
        intro h
        have he := PicardLiteralKernel.permutation_eq_one_of_strictMono s hm p.symm h
        exact hne (Equiv.symm_bijective.injective (he.trans rfl))
      rw [hp p hnot, map_zero]
    · simp
  · rw [Set.indicator_of_notMem hm, hz hm, smul_zero]

/-- The normalized symmetric average is injective on chronological support. -/
theorem average_injective (n : ℕ)
    (f g : Lp (OrderedWienerTensor.HilbertPower S n) 2 (TensorTimePower.timePi n))
    (hf : f ∈ supported S n) (hg : g ∈ supported S n)
    (hfg : TensorTimePermutation.average S n f = TensorTimePermutation.average S n g) : f = g := by
  have h := congrArg (cut S n) hfg
  rw [cut_average S n f hf, cut_average S n g hg] at h
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h' := congrArg (fun z ↦ (Nat.factorial n : ℝ) • z) h
  simpa only [smul_smul, mul_inv_cancel₀ hn, one_smul] using h'

section GraphDomains

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- A chronological rectangle realizes a tensor-valued function supported on
strictly increasing time tuples, even when interval endpoints coincide. -/
theorem rectangle_supported (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (OrderedWienerCompletion.rectangleTensor G N n r) ∈
        supported (PicardLiteralSpatial.Spatial G N) n := by
  apply (mem_supported_iff _ _ _).mpr
  have hc : ∀ᵐ s ∂TensorTimePower.timePi n, ∀ i : Fin n,
      OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i) (s i) =
        (Ioc (r.left i) (r.right i)).indicator
          (fun _ ↦ CoordinateNoiseIntegral.vector G N (r.site i)) (s i) :=
    ae_all_iff.mpr (fun i ↦
      (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin n ↦ HilbertStepEnergy.timeMeasure) i).ae_eq_comp
          (OrderedWienerFirst.cutoff_ae_eq G N (r.left i) (r.right i) (r.site i)))
  filter_upwards [TensorTimePower.realize_pure_ae_eq (PicardLiteralSpatial.Spatial G N) n
    (fun i : Fin n ↦ OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i)), hc]
    with s hs hc hnot
  change TensorTimePower.realize _ n
    (OrderedWienerTensor.pureHilbert _ _) s = _ at hs
  change TensorTimePower.realize _ n (OrderedWienerTensor.pureHilbert _ _) s = 0
  rw [hs]
  by_contra hne
  have hall : ∀ i : Fin n, s i ∈ Ioc (r.left i) (r.right i) := by
    intro i
    by_contra hi
    have hz : OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i) (s i) = 0 :=
      (hc i).trans (Set.indicator_of_notMem hi _)
    apply hne
    apply norm_eq_zero.mp
    rw [OrderedWienerTensor.pureHilbert, Completion.norm_coe,
      OrderedWienerTensor.norm_pure]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, norm_zero])
  exact hnot (fun i j hij ↦ (hall i).2.trans_lt ((r.separated i j hij).trans_lt (hall j).1))

/-- Every tensor in the independently constructed chronological completion has
actual strict chronological product-time support. -/
theorem completed_supported (n : ℕ) (h : OrderedWienerCompletion.Domain G N n) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (OrderedWienerCompletion.tensor G N n h) ∈
        supported (PicardLiteralSpatial.Spatial G N) n := by
  let A := (supported (PicardLiteralSpatial.Spatial G N) n).comap
    ((TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n).comp
      (OrderedWienerCompletion.tensor G N n)).toLinearMap
  have hA : IsClosed (A : Set (OrderedWienerCompletion.Domain G N n)) :=
    (isClosed_supported _ n).preimage
      ((TensorTimePower.realize _ n).continuous.comp
        (OrderedWienerCompletion.tensor G N n).continuous)
  change h ∈ A
  refine Completion.induction_on h hA ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  change TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
    (SimpleIntegralCompletion.integral (OrderedWienerCompletion.rawTensor G N n)
      ((SeparationQuotient.mk c : OrderedWienerCompletion.NullQuotient G N n) :
        OrderedWienerCompletion.Domain G N n)) ∈ supported (PicardLiteralSpatial.Spatial G N) n
  erw [SimpleIntegralCompletion.integral_mk]
  change TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
    (OrderedWienerCompletion.rawTensor G N n c) ∈ supported (PicardLiteralSpatial.Spatial G N) n
  let c' : OrderedWienerCompletion.Rectangle V →₀ ℝ := c
  change TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
    (∑ r ∈ c'.support,
      c' r •
        OrderedWienerCompletion.rectangleTensor G N n r) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro r hr
  rw [map_smul]
  exact Submodule.smul_mem _ _ (rectangle_supported G N n r)

/-- The completed symmetric map is exactly the unchanged normalized average of
its independent unsymmetrized deterministic tensor. -/
theorem completed_average (n : ℕ) (h : OrderedWienerCompletion.Domain G N n) :
    OrderedWienerIntegral.tensor G N n h =
      OrderedWienerTensor.average (OrderedWienerFirst.Domain G N) n
        (OrderedWienerCompletion.tensor G N n h) := by
  refine Completion.induction_on h
    (isClosed_eq (OrderedWienerIntegral.tensor G N n).continuous
      ((OrderedWienerTensor.average _ n).continuous.comp
        (OrderedWienerCompletion.tensor G N n).continuous)) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  erw [OrderedWienerIntegral.tensor_mk]
  change _ = OrderedWienerTensor.average _ n (SimpleIntegralCompletion.integral _ _)
  erw [SimpleIntegralCompletion.integral_mk]
  change OrderedWienerIntegral.rawSym G N n c =
    OrderedWienerTensor.average _ n (OrderedWienerCompletion.rawTensor G N n c)
  let c' : OrderedWienerCompletion.Rectangle V →₀ ℝ := c
  change (∑ r ∈ c'.support,
      c' r • OrderedWienerIntegral.rectangle G N n r) =
    OrderedWienerTensor.average _ n
      (∑ r ∈ c'.support,
        c' r •
          OrderedWienerCompletion.rectangleTensor G N n r)
  rw [map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [OrderedWienerCompletion.rectangleTensor, OrderedWienerFixedGrid.rectangle,
    OrderedWienerTensor.average_pureHilbert]
  rfl

/-- Every positive-order full deterministic tensor with genuine chronological
support has an actual preimage in the original rectangle completion. -/
theorem exists_completed {n : ℕ} (hn : 0 < n)
    (h : OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n)
    (hh : TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n h ∈
      supported (PicardLiteralSpatial.Spatial G N) n) :
    ∃ k : OrderedWienerCompletion.Domain G N n,
      OrderedWienerCompletion.tensor G N n k = h := by
  obtain ⟨k, hk⟩ := OrderedWienerChronologicalDensity.exists_ordered_preimage G N hn
    ⟨OrderedWienerTensor.average _ n h, OrderedWienerTensor.average_mem _ _⟩
  refine ⟨k, (TensorTimePower.realize _ n).injective ?_⟩
  apply average_injective _ n _ _ (completed_supported G N n k) hh
  rw [← TensorTimePermutation.realize_average, ← TensorTimePermutation.realize_average,
    ← completed_average, hk]

end GraphDomains
end PAM.TensorTimeChronological
