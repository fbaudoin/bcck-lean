module
public import BCCK.RealSeriesUniqueness
public import BCCK.IsonormalTimeTransport
public import BCCK.IsonormalWickIsometryLaw
public import BCCK.GivenWickSeries
public import BCCK.WickDiagonalDensity
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.Normed.Group.Quotient

/-! # Original chaos pairs with a common coordinate-law representative -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology TensorProduct
noncomputable section
namespace BCCK.IsonormalCommonLaw

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P) (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H)

local notation "T" => TemporalNoise.Space H
local notation "F" => Lp ℝ 2 P
local notation "D'" => IsonormalTimeTransport.data D e

def observe (ω : Ω) (f : T) : ℝ := D.W f ω

theorem measurable_observe : Measurable (observe D) :=
  Measurable.of_eval (fun f ↦ D.measurable f)

def law : Measure (T → ℝ) := P.map (observe D)

theorem measurePreserving_left : MeasurePreserving (observe D) P (law D) :=
  ⟨measurable_observe D,rfl⟩

theorem measurePreserving_right : MeasurePreserving (observe D') P (law D) :=
  ⟨measurable_observe D', IsonormalTimeTransport.law D e⟩

def pullLeft : Lp ℝ 2 (law D) →ₗᵢ[ℝ] F :=
  Lp.compMeasurePreservingₗᵢ ℝ (observe D) (measurePreserving_left D)

def pullRight : Lp ℝ 2 (law D) →ₗᵢ[ℝ] F :=
  Lp.compMeasurePreservingₗᵢ ℝ (observe D') (measurePreserving_right D e)

def pair : Lp ℝ 2 (law D) →ₗᵢ[ℝ] F × F where
  toLinearMap := (pullLeft D).toLinearMap.prod (pullRight D e).toLinearMap
  norm_map' f := by
    change max ‖pullLeft D f‖ ‖pullRight D e f‖ = ‖f‖
    rw [(pullLeft D).norm_map,(pullRight D e).norm_map,max_self]

def space : Submodule ℝ (F × F) := (pair D e).toLinearMap.range

theorem closed : IsClosed (space D e : Set (F × F)) :=
  (pair D e).isometry.isUniformInducing.isComplete_range.isClosed

local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)
local notation "W'" => PAM.WickCylinderProjection.value (IsonormalData.Data.isometry D')
  (GivenWickAverage.law D')

/-- Actual Wick pairs on the same original sample space share a single coordinate-law class. -/
theorem wick_pair_mem (v : T) : (W v,W' v) ∈ space D e := by
  let g := fun c : T → ℝ ↦ Real.exp (c v - ‖v‖^2/2)
  have hg : Measurable g := ((measurable_pi_apply v).sub measurable_const).exp
  have he : (W v : Ω → ℝ) =ᵐ[P] g ∘ observe D := IsonormalWickIsometryLaw.value_ae D v
  have he' : (W' v : Ω → ℝ) =ᵐ[P] g ∘ observe D' := IsonormalWickIsometryLaw.value_ae D' v
  have hm2 : MemLp g 2 (law D) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable (measurable_observe D).aemeasurable).mpr
      ((Lp.memLp (W v)).ae_eq he)
  refine ⟨hm2.toLp g,?_⟩
  apply Prod.ext
  · change pullLeft D (hm2.toLp g) = W v
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_left D)).trans
      (((measurePreserving_left D).quasiMeasurePreserving.ae_eq_comp hm2.coeFn_toLp).trans he.symm)
  · change pullRight D e (hm2.toLp g) = W' v
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_right D e)).trans
      (((measurePreserving_right D e).quasiMeasurePreserving.ae_eq_comp hm2.coeFn_toLp).trans he'.symm)

variable [CompleteSpace H] [P.IsComplete]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

private theorem wick_term_scaled (D₀ : IsonormalData.Data H Ω P) (v : T) (r : ℝ) :
    GivenWickSeries.term D₀ basis (r • v) = (fun n ↦ r^n • GivenWickSeries.term D₀ basis v n) := by
  funext n
  unfold GivenWickSeries.term
  rw [PAM.WienerDiagonalTensor.diagonal_smul,map_smul,smul_comm]

/-- Paired original diagonal chaos coefficients share an actual common coordinate-law class. -/
theorem diagonal_pair_mem (v : T) (n : ℕ) :
    (HilbertWienerTransport.integral D basis n (PAM.WienerDiagonalTensor.diagonal T n v),
      HilbertWienerTransport.integral D' basis n (PAM.WienerDiagonalTensor.diagonal T n v)) ∈ space D e := by
  let S := space D e
  let _ : IsClosed (S : Set (F × F)) := closed D e
  let Q := S.mkQL
  let A : ℕ → F × F := fun n ↦ (GivenWickSeries.term D basis v n, GivenWickSeries.term D' basis v n)
  have hs (r : ℝ) : HasSum (fun n ↦ r^n • A n) (W (r • v),W' (r • v)) := by
    have h₁ := GivenWickSeries.hasSum_term D basis (r • v)
    have h₂ := GivenWickSeries.hasSum_term D' basis (r • v)
    rw [wick_term_scaled basis D v r] at h₁
    rw [wick_term_scaled basis D' v r] at h₂
    exact h₁.prodMk h₂
  have hq (r : ℝ) : HasSum (fun n ↦ r^n • Q (A n)) 0 := by
    have hz : Q (W (r • v),W' (r • v)) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (wick_pair_mem D e (r • v))
    have h := Q.hasSum (hs r)
    rw [hz] at h
    simpa only [map_smul] using h
  have hfun : (fun n ↦ Q (A n)) = 0 :=
    RealSeriesUniqueness.coefficients_eq (fun _ ↦ 0) _ _
      (Eventually.of_forall hq) (Eventually.of_forall (fun _ ↦ by simp))
  have ha : A n ∈ S := (Submodule.Quotient.mk_eq_zero S).mp (congrFun hfun n)
  have hh := S.smul_mem (n.factorial:ℝ) ha
  have hfac : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simpa only [A,GivenWickSeries.term,Prod.smul_mk,smul_smul,mul_inv_cancel₀ hfac,one_smul] using hh

/-- Actual symmetric chaos pairs remain in the common coordinate-law image. -/
theorem kernel_pair_mem (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    (HilbertWienerTransport.integral D basis n f,
      HilbertWienerTransport.integral D' basis n f) ∈ space D e := by
  let J := (HilbertWienerTransport.integral D basis n).prod
    (HilbertWienerTransport.integral D' basis n)
  let S := (space D e).comap J.toLinearMap
  have hd := WickDiagonalDensity.diagonal_span_dense D basis n
  have hspan : Submodule.span ℝ (Set.range (PAM.WienerDiagonalTensor.diagonal T n)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact diagonal_pair_mem D e basis v n
  have hc : IsClosed (S : Set (HilbertWienerTransport.Kernel H n)) :=
    (closed D e).preimage J.continuous
  exact closure_minimal hspan hc (hd f)

/-- Countable convergent original chaos sums share the same coordinate-law image. -/
theorem series_pair_mem (f : (n : ℕ) → HilbertWienerTransport.Kernel H n) (F₁ F₂ : F)
    (h₁ : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) F₁)
    (h₂ : HasSum (fun n ↦ HilbertWienerTransport.integral D' basis n (f n)) F₂) :
    (F₁,F₂) ∈ space D e := by
  apply (closed D e).mem_of_tendsto (h₁.prodMk h₂)
  apply Eventually.of_forall
  intro I
  apply (space D e).sum_mem
  intro n _
  exact kernel_pair_mem D e basis n (f n)

omit [CompleteSpace H] [P.IsComplete] in
/-- Countable families in the common original image have the same joint law. -/
theorem countable_law {I : Type*} [Countable I] (u v : I → F)
    (h : ∀ i, (u i,v i) ∈ space D e) :
    IdentDistrib (fun ω i ↦ u i ω) (fun ω i ↦ v i ω) P P := by
  classical
  have h' (i : I) : ∃ g : Lp ℝ 2 (law D), pair D e g = (u i,v i) := h i
  choose g hg using h'
  let G := fun z : T → ℝ ↦ fun i ↦ g i z
  have hm : Measurable G := Measurable.of_eval
    (fun i ↦ (Lp.stronglyMeasurable (g i)).measurable)
  have hD : IdentDistrib (observe D) (observe D') P P :=
    ⟨(measurable_observe D).aemeasurable,(measurable_observe D').aemeasurable,
      (measurePreserving_right D e).map_eq.symm⟩
  have hL (i : I) : (u i : Ω → ℝ) =ᵐ[P] (g i : (T → ℝ) → ℝ) ∘ observe D := by
    have eq := congrArg Prod.fst (hg i)
    change pullLeft D (g i) = u i at eq
    rw [← eq]
    exact Lp.coeFn_compMeasurePreserving (g i) (measurePreserving_left D)
  have hR (i : I) : (v i : Ω → ℝ) =ᵐ[P] (g i : (T → ℝ) → ℝ) ∘ observe D' := by
    have eq := congrArg Prod.snd (hg i)
    change pullRight D e (g i) = v i at eq
    rw [← eq]
    exact Lp.coeFn_compMeasurePreserving (g i) (measurePreserving_right D e)
  have ha : (fun ω i ↦ u i ω) =ᵐ[P] G ∘ observe D :=
    (ae_all_iff.mpr hL).mono (fun _ h ↦ funext h)
  have hb : (fun ω i ↦ v i ω) =ᵐ[P] G ∘ observe D' :=
    (ae_all_iff.mpr hR).mono (fun _ h ↦ funext h)
  have hG := hD.comp hm
  exact (IdentDistrib.of_ae_eq hG.aemeasurable_fst ha.symm).symm.trans
    (hG.trans (IdentDistrib.of_ae_eq hG.aemeasurable_snd hb.symm))

omit [CompleteSpace H] [P.IsComplete] in
/-- All product-coordinate laws are preserved for any original scalar representatives. -/
theorem joint_law_versions {I : Type*} (u v : I → F) (h : ∀ i, (u i,v i) ∈ space D e)
    (f g : I → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfu : ∀ i, f i =ᵐ[P] u i) (hgv : ∀ i, g i =ᵐ[P] v i) :
    IdentDistrib (fun ω i ↦ f i ω) (fun ω i ↦ g i ω) P P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hu : Measurable (fun ω i ↦ f i ω) := Measurable.of_eval hf
  have hv : Measurable (fun ω i ↦ g i ω) := Measurable.of_eval hg
  refine ⟨hu.aemeasurable,hv.aemeasurable,?_⟩
  apply IsProjectiveLimit.unique
    (P := fun S : Finset I ↦ P.map (fun ω (i : S) ↦ f i ω))
  · intro S
    rw [Measure.map_map (Finset.measurable_restrict S) hu]
    rfl
  · intro S
    rw [Measure.map_map (Finset.measurable_restrict S) hv]
    have heF : (fun ω (i : S) ↦ f i ω) =ᵐ[P] fun ω (i : S) ↦ u i ω :=
      (ae_all_iff.mpr (fun i : S ↦ hfu i)).mono (fun _ h ↦ funext h)
    have heG : (fun ω (i : S) ↦ g i ω) =ᵐ[P] fun ω (i : S) ↦ v i ω :=
      (ae_all_iff.mpr (fun i : S ↦ hgv i)).mono (fun _ h ↦ funext h)
    have hL := countable_law D e (fun i : S ↦ u i) (fun i : S ↦ v i) (fun i ↦ h i)
    exact (Measure.map_congr heG).trans (hL.map_eq.symm.trans (Measure.map_congr heF.symm))

omit [CompleteSpace H] [P.IsComplete] in
theorem joint_law {I : Type*} (u v : I → F) (h : ∀ i, (u i,v i) ∈ space D e) :
    IdentDistrib (fun ω i ↦ u i ω) (fun ω i ↦ v i ω) P P :=
  joint_law_versions D e u v h _ _ (fun i ↦ (Lp.stronglyMeasurable (u i)).measurable)
    (fun i ↦ (Lp.stronglyMeasurable (v i)).measurable)
    (fun _ ↦ EventuallyEq.rfl) (fun _ ↦ EventuallyEq.rfl)

end BCCK.IsonormalCommonLaw
