module

public import BCCK.SemigroupGeneratorDerivative
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # Symmetry of a semigroup from its actual unbounded generator

The generator graph is exactly the original orbit's right-derivative relation.
Its dense domain and symmetric pairing imply the symmetric pairing of every
nonnegative-time operator. No kernel symmetry or bounded original generator
is assumed. These are original semigroup/generator data, not a heat-kernel
operator constructed using the kernel symmetry to be proved.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace BCCK.SemigroupGeneratorSymmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : ℝ → H →L[ℝ] H)
  (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (P s).comp (P t) = P (s + t))
  (A : H →ₗ.[ℝ] H)
  (hgen : ∀ f a : H, HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0 ↔
    (f, a) ∈ A.graph)

include hgen
omit [CompleteSpace H] in
/-- Every actual generator vector has its stipulated original right derivative. -/
theorem hasDerivWithinAt_zero (u : A.domain) :
    HasDerivWithinAt (fun t : ℝ ↦ P t (u : H)) (A u) (Ici 0) 0 := by
  apply (hgen u (A u)).mpr
  exact (LinearPMap.mem_graph_iff _).mpr ⟨u, rfl, rfl⟩

include hadd
omit [CompleteSpace H] in
/-- Actual semigroup commutation transports the generator graph, hence its domain. -/
theorem evolution_generator (u : A.domain) (t : ℝ) (ht : 0 ≤ t) :
    ∃ v : A.domain, (v : H) = P t u ∧ A v = P t (A u) := by
  have hd := (P t).hasFDerivAt.comp_hasDerivWithinAt 0
    (hasDerivWithinAt_zero P A hgen u)
  have he : HasDerivWithinAt (fun s : ℝ ↦ P s (P t u)) (P t (A u)) (Ici 0) 0 := by
    apply hd.congr_of_mem
    · intro s hs
      change P s (P t u) = P t (P s u)
      have hst := congrArg (fun T : H →L[ℝ] H ↦ T (u : H)) (hadd s t hs ht)
      have hts := congrArg (fun T : H →L[ℝ] H ↦ T (u : H)) (hadd t s ht hs)
      simp only [ContinuousLinearMap.comp_apply] at hst hts
      rw [hst, hts, add_comm s t]
    · exact le_rfl
  exact (LinearPMap.mem_graph_iff _).mp ((hgen _ _).mp he)

variable (hc : ∀ f : H, Continuous (fun t : ℝ ↦ P t f))
  (hzero : P 0 = ContinuousLinearMap.id ℝ H)
  (hSym : ∀ u v : A.domain, inner ℝ (A u) (v : H) = inner ℝ (u : H) (A v))

include hc hzero hSym
/-- The original symmetric generator makes heat pairings symmetric on its actual domain. -/
theorem pairing_domain (f g : A.domain) (T : ℝ) (hT : 0 ≤ T) :
    inner ℝ (P T (f : H)) (g : H) = inner ℝ (f : H) (P T (g : H)) := by
  have hcont : Continuous (fun s : ℝ ↦ inner ℝ (P s (f : H)) (P (T - s) (g : H))) :=
    (hc f).inner ((hc g).comp (continuous_const.sub continuous_id))
  have hd : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun r : ℝ ↦ inner ℝ (P r (f : H)) (P (T - r) (g : H)))
        0 (Ici s) s := by
    intro s hs
    have hf := SemigroupGeneratorDerivative.hasDerivWithinAt_time P hadd
      (hasDerivWithinAt_zero P A hgen f) s hs.1
    have hg : HasDerivAt (fun r : ℝ ↦ P (T - r) (g : H)) (-P (T - s) (A g)) s := by
      have hg := (SemigroupGeneratorDerivative.hasDerivAt_time P hadd hc
        (hasDerivWithinAt_zero P A hgen g) (T - s) (sub_pos.mpr hs.2)).scomp s
          ((hasDerivAt_const s T).sub (hasDerivAt_id s))
      simpa only [Function.comp_def, id_eq, zero_sub, neg_smul, one_smul] using hg
    obtain ⟨u, hu, hAu⟩ := evolution_generator P hadd A hgen f s hs.1
    obtain ⟨v, hv, hAv⟩ := evolution_generator P hadd A hgen g (T - s) (sub_nonneg.mpr hs.2.le)
    have hp : inner ℝ (P s (A f)) (P (T - s) (g : H)) =
        inner ℝ (P s (f : H)) (P (T - s) (A g)) := by
      simpa only [hu, hv, hAu, hAv] using hSym u v
    have he := hf.inner ℝ hg.hasDerivWithinAt
    rw [inner_neg_right, hp, neg_add_cancel] at he
    exact he
  have he := constant_of_has_deriv_right_zero hcont.continuousOn hd T ⟨hT, le_rfl⟩
  simpa only [sub_self, sub_zero, hzero, ContinuousLinearMap.id_apply] using he

end BCCK.SemigroupGeneratorSymmetry

namespace BCCK.SemigroupGeneratorSymmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Density extends actual generator-domain symmetry to every original Hilbert vector. -/
theorem pairing (P : ℝ → H →L[ℝ] H)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (P s).comp (P t) = P (s + t))
    (A : H →ₗ.[ℝ] H)
    (hgen : ∀ f a : H, HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0 ↔
      (f, a) ∈ A.graph)
    (hc : ∀ f : H, Continuous (fun t : ℝ ↦ P t f))
    (hzero : P 0 = ContinuousLinearMap.id ℝ H)
    (hSym : ∀ u v : A.domain, inner ℝ (A u) (v : H) = inner ℝ (u : H) (A v))
    (hdense : Dense (A.domain : Set H)) (t : ℝ) (ht : 0 ≤ t) (f g : H) :
    inner ℝ (P t f) g = inner ℝ f (P t g) := by
  have hfirst (v : A.domain) : ∀ u : H, inner ℝ (P t u) (v : H) = inner ℝ u (P t v) := by
    have hclosed : IsClosed {u : H | inner ℝ (P t u) (v : H) = inner ℝ u (P t v)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hsub : (A.domain : Set H) ⊆ {u : H | inner ℝ (P t u) (v : H) = inner ℝ u (P t v)} := by
      intro u hu
      exact pairing_domain P hadd A hgen hc hzero hSym ⟨u, hu⟩ v t ht
    have hall := closure_minimal hsub hclosed
    rw [hdense.closure_eq] at hall
    exact fun u ↦ hall (mem_univ u)
  have hclosed : IsClosed {v : H | inner ℝ (P t f) v = inner ℝ f (P t v)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : (A.domain : Set H) ⊆ {v : H | inner ℝ (P t f) v = inner ℝ f (P t v)} :=
    fun v hv ↦ hfirst ⟨v, hv⟩ f
  have hall := closure_minimal hsub hclosed
  rw [hdense.closure_eq] at hall
  exact hall (mem_univ g)

/-- A genuinely selfadjoint original unbounded generator implies selfadjoint time operators. -/
theorem isSelfAdjoint (P : ℝ → H →L[ℝ] H)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (P s).comp (P t) = P (s + t))
    (A : H →ₗ.[ℝ] H)
    (hgen : ∀ f a : H, HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0 ↔
      (f, a) ∈ A.graph)
    (hc : ∀ f : H, Continuous (fun t : ℝ ↦ P t f))
    (hzero : P 0 = ContinuousLinearMap.id ℝ H) (hA : IsSelfAdjoint A)
    (t : ℝ) (ht : 0 ≤ t) : IsSelfAdjoint (P t) := by
  have hformal := LinearPMap.adjoint_isFormalAdjoint (T := A) hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hformal
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (pairing P hadd A hgen hc hzero hformal hA.dense_domain t ht)

end BCCK.SemigroupGeneratorSymmetry
