module
public import BCCK.IsonormalCommonLaw
public import BCCK.SharedIsonormalBrownian

/-! # Laws of Wiener chaos sums do not depend on the choice of the noise

`IsonormalCommonLaw` compares a noise with its image under a temporal isometry on one
probability space. Here `D` and `E` are two isonormal processes over the same Hilbert space `H`,
on two unrelated probability spaces. Chaos sums with the same kernels are images of one
function on the common coordinate space, so they have the same moments of every real order.
The Hilbert bases used to construct the two stochastic integrals may also differ.

The last section provides one isonormal process over every real Hilbert space. It is used to
define quantities that depend on `H` only.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology TensorProduct
noncomputable section
namespace BCCK.NoiseLaw

variable {H Ω Ω' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  (D : IsonormalData.Data H Ω P) (E : IsonormalData.Data H Ω' P')

local notation "T" => TemporalNoise.Space H
local notation "F" => Lp ℝ 2 P
local notation "F'" => Lp ℝ 2 P'
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)
local notation "W'" => PAM.WickCylinderProjection.value E.isometry (GivenWickAverage.law E)

/-- Two isonormal processes over the same Hilbert space have the same coordinate law. -/
theorem law_eq : P'.map (IsonormalCommonLaw.observe E) = IsonormalCommonLaw.law D :=
  (PAM.GaussianProcessLaw.joint E.W D.W E.gaussian D.gaussian E.centered D.centered
    (fun f g ↦ (IsonormalIsometryLaw.covariance E f g).trans
      (IsonormalIsometryLaw.covariance D f g).symm) E.measurable D.measurable).map_eq

theorem measurePreserving_observe :
    MeasurePreserving (IsonormalCommonLaw.observe E) P' (IsonormalCommonLaw.law D) :=
  ⟨IsonormalCommonLaw.measurable_observe E, law_eq D E⟩

/-- Composition of a function on the coordinate space with the second noise. -/
def pull : Lp ℝ 2 (IsonormalCommonLaw.law D) →ₗᵢ[ℝ] F' :=
  Lp.compMeasurePreservingₗᵢ ℝ (IsonormalCommonLaw.observe E) (measurePreserving_observe D E)

/-- One function on the coordinate space, read through both noises. -/
def pair : Lp ℝ 2 (IsonormalCommonLaw.law D) →ₗᵢ[ℝ] F × F' where
  toLinearMap := (IsonormalCommonLaw.pullLeft D).toLinearMap.prod (pull D E).toLinearMap
  norm_map' f := by
    change max ‖IsonormalCommonLaw.pullLeft D f‖ ‖pull D E f‖ = ‖f‖
    rw [(IsonormalCommonLaw.pullLeft D).norm_map, (pull D E).norm_map, max_self]

/-- Pairs of random variables given by the same function of the two noises. -/
def space : Submodule ℝ (F × F') := (pair D E).toLinearMap.range

theorem closed : IsClosed (space D E : Set (F × F')) :=
  (pair D E).isometry.isUniformInducing.isComplete_range.isClosed

/-- Wick exponentials of the same test function form such a pair. -/
theorem wick_pair_mem (v : T) : (W v, W' v) ∈ space D E := by
  let g := fun c : T → ℝ ↦ Real.exp (c v - ‖v‖^2/2)
  have hg : Measurable g := ((measurable_pi_apply v).sub measurable_const).exp
  have he : (W v : Ω → ℝ) =ᵐ[P] g ∘ IsonormalCommonLaw.observe D :=
    IsonormalWickIsometryLaw.value_ae D v
  have he' : (W' v : Ω' → ℝ) =ᵐ[P'] g ∘ IsonormalCommonLaw.observe E :=
    IsonormalWickIsometryLaw.value_ae E v
  have hm2 : MemLp g 2 (IsonormalCommonLaw.law D) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable
      (IsonormalCommonLaw.measurable_observe D).aemeasurable).mpr
      ((Lp.memLp (W v)).ae_eq he)
  refine ⟨hm2.toLp g, ?_⟩
  apply Prod.ext
  · change IsonormalCommonLaw.pullLeft D (hm2.toLp g) = W v
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ (IsonormalCommonLaw.measurePreserving_left D)).trans
      (((IsonormalCommonLaw.measurePreserving_left D).quasiMeasurePreserving.ae_eq_comp
        hm2.coeFn_toLp).trans he.symm)
  · change pull D E (hm2.toLp g) = W' v
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_observe D E)).trans
      (((measurePreserving_observe D E).quasiMeasurePreserving.ae_eq_comp
        hm2.coeFn_toLp).trans he'.symm)

private theorem wick_term_scaled {Ω₀ κ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [CompleteSpace H] [P₀.IsComplete] (D₀ : IsonormalData.Data H Ω₀ P₀)
    (b : HilbertBasis κ ℝ (TemporalNoise.Space H)) (v : T) (r : ℝ) :
    GivenWickSeries.term D₀ b (r • v) = (fun n ↦ r^n • GivenWickSeries.term D₀ b v n) := by
  funext n
  unfold GivenWickSeries.term
  rw [PAM.WienerDiagonalTensor.diagonal_smul, map_smul, smul_comm]

variable [CompleteSpace H] [P.IsComplete] [P'.IsComplete] {ι ι' : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (basis' : HilbertBasis ι' ℝ (TemporalNoise.Space H))

/-- Multiple integrals of a diagonal tensor against the two noises form such a pair. -/
theorem diagonal_pair_mem (v : T) (n : ℕ) :
    (HilbertWienerTransport.integral D basis n (PAM.WienerDiagonalTensor.diagonal T n v),
      HilbertWienerTransport.integral E basis' n (PAM.WienerDiagonalTensor.diagonal T n v)) ∈
        space D E := by
  let S := space D E
  let _ : IsClosed (S : Set (F × F')) := closed D E
  let Q := S.mkQL
  let A : ℕ → F × F' := fun n ↦
    (GivenWickSeries.term D basis v n, GivenWickSeries.term E basis' v n)
  have hs (r : ℝ) : HasSum (fun n ↦ r^n • A n) (W (r • v), W' (r • v)) := by
    have h₁ := GivenWickSeries.hasSum_term D basis (r • v)
    have h₂ := GivenWickSeries.hasSum_term E basis' (r • v)
    rw [wick_term_scaled D basis v r] at h₁
    rw [wick_term_scaled E basis' v r] at h₂
    exact h₁.prodMk h₂
  have hq (r : ℝ) : HasSum (fun n ↦ r^n • Q (A n)) 0 := by
    have hz : Q (W (r • v), W' (r • v)) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (wick_pair_mem D E (r • v))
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

/-- Multiple integrals of any symmetric kernel against the two noises form such a pair. -/
theorem kernel_pair_mem (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    (HilbertWienerTransport.integral D basis n f,
      HilbertWienerTransport.integral E basis' n f) ∈ space D E := by
  let J := (HilbertWienerTransport.integral D basis n).prod
    (HilbertWienerTransport.integral E basis' n)
  let S := (space D E).comap J.toLinearMap
  have hd := WickDiagonalDensity.diagonal_span_dense D basis n
  have hspan : Submodule.span ℝ (Set.range (PAM.WienerDiagonalTensor.diagonal T n)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact diagonal_pair_mem D E basis basis' v n
  have hc : IsClosed (S : Set (HilbertWienerTransport.Kernel H n)) :=
    (closed D E).preimage J.continuous
  exact closure_minimal hspan hc (hd f)

/-- Convergent chaos sums with the same kernels form such a pair. -/
theorem series_pair_mem (f : (n : ℕ) → HilbertWienerTransport.Kernel H n) (u : F) (v : F')
    (hu : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) u)
    (hv : HasSum (fun n ↦ HilbertWienerTransport.integral E basis' n (f n)) v) :
    (u, v) ∈ space D E := by
  apply (closed D E).mem_of_tendsto (hu.prodMk hv)
  apply Eventually.of_forall
  intro I
  apply (space D E).sum_mem
  intro n _
  exact kernel_pair_mem D E basis basis' n (f n)

private theorem integral_comp {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {φ : Y → Z} (h : MeasurePreserving φ μ ν)
    {f : Z → ℝ} (hf : Measurable f) : ∫ y, f (φ y) ∂μ = ∫ z, f z ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

omit [CompleteSpace H] [P.IsComplete] [P'.IsComplete] in
/-- The two members of such a pair have the same moments of every real order. -/
theorem moment_eq (u : F) (v : F') (h : (u, v) ∈ space D E) (q : ℝ) :
    ∫ ω, u ω ^ q ∂P = ∫ ω, v ω ^ q ∂P' := by
  obtain ⟨g, hg⟩ := h
  have hu : IsonormalCommonLaw.pullLeft D g = u := congrArg Prod.fst hg
  have hv : pull D E g = v := congrArg Prod.snd hg
  have hm : Measurable (fun z ↦ g z ^ q) := (Lp.stronglyMeasurable g).measurable.pow_const q
  have hu' : (u : Ω → ℝ) =ᵐ[P] g ∘ IsonormalCommonLaw.observe D := by
    rw [← hu]
    exact Lp.coeFn_compMeasurePreserving g (IsonormalCommonLaw.measurePreserving_left D)
  have hv' : (v : Ω' → ℝ) =ᵐ[P'] g ∘ IsonormalCommonLaw.observe E := by
    rw [← hv]
    exact Lp.coeFn_compMeasurePreserving g (measurePreserving_observe D E)
  calc ∫ ω, u ω ^ q ∂P = ∫ ω, g (IsonormalCommonLaw.observe D ω) ^ q ∂P :=
        integral_congr_ae (hu'.mono fun ω h ↦ congrArg (· ^ q) h)
    _ = ∫ z, g z ^ q ∂IsonormalCommonLaw.law D :=
        integral_comp (IsonormalCommonLaw.measurePreserving_left D) hm
    _ = ∫ ω, g (IsonormalCommonLaw.observe E ω) ^ q ∂P' :=
        (integral_comp (measurePreserving_observe D E) hm).symm
    _ = ∫ ω, v ω ^ q ∂P' :=
        (integral_congr_ae (hv'.mono fun ω h ↦ congrArg (· ^ q) h)).symm

/-- **Independence of the noise.** Chaos sums with the same kernels, driven by two isonormal
processes over the same Hilbert space, have the same moments of every real order. -/
theorem chaos_moment_eq (f : (n : ℕ) → HilbertWienerTransport.Kernel H n) (u : F) (v : F')
    (hu : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) u)
    (hv : HasSum (fun n ↦ HilbertWienerTransport.integral E basis' n (f n)) v) (q : ℝ) :
    ∫ ω, u ω ^ q ∂P = ∫ ω, v ω ^ q ∂P' :=
  moment_eq D E u v (series_pair_mem D E basis basis' f u v hu hv) q

section Canonical
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Index set of a chosen Hilbert basis of `L²(ℝ₊; H)`. -/
def basisIndex : Set (TemporalNoise.Space H) :=
  (exists_hilbertBasis ℝ (TemporalNoise.Space H)).choose

/-- A chosen Hilbert basis of `L²(ℝ₊; H)`. -/
def canonicalBasis : HilbertBasis (basisIndex H) ℝ (TemporalNoise.Space H) :=
  (exists_hilbertBasis ℝ (TemporalNoise.Space H)).choose_spec.choose

/-- An isonormal process on `L²(ℝ₊; H)`, on a complete product Gaussian probability space. -/
def canonicalNoise : IsonormalData.Data H (IsonormalConstruction.Sample (basisIndex H))
    (IsonormalConstruction.law (basisIndex H)) :=
  SharedIsonormalBrownian.data (canonicalBasis H)

end Canonical

end BCCK.NoiseLaw
