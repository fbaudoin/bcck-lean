module

public import PAM.GaussianMultiaffine
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sharp Gaussian estimates for finite signed squarefree expansions

This adapter compiles literal squarefree monomial sums into the previously checked recursive
multiaffine class. It does not assert density in a fixed Gaussian L2 space.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
namespace PAM.GaussianSquarefree

/-- Pack ordinary finite coordinates into the existing recursive product space. -/
def pack : (n : ℕ) → (Fin n → ℝ) → GaussianMultiaffine.Space n
  | 0, _ => ()
  | n + 1, z => (pack n (fun i ↦ z i.castSucc), z (Fin.last n))

/-- Packing preserves the actual independent standard Gaussian law. -/
theorem measurePreserving_pack (n : ℕ) :
    MeasurePreserving (pack n) (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))
      (GaussianMultiaffine.law n) := by
  induction n with
  | zero =>
    refine ⟨measurable_const, ?_⟩
    simp [pack, GaussianMultiaffine.law, Measure.map_const]
  | succ n ih =>
    have h := (ih.prod (MeasurePreserving.id (gaussianReal 0 1))).comp
      (Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) (Fin.last n)))
    convert h using 1
    · ext z
      · simp [pack, MeasurableEquiv.piFinSuccAbove]
        rfl
      · rfl
    · rfl

/-- Compile finitely many signed monomials; natural-number supports ignore unused coordinates. -/
def compile {I : Type*} [Fintype I] (s : I → Finset ℕ) :
    (n : ℕ) → (I → ℝ) → GaussianMultiaffine.Polynomial n
  | 0, a => ∑ i, a i
  | n + 1, a =>
    (compile s n (fun i ↦ if n ∈ s i then 0 else a i),
      compile s n (fun i ↦ if n ∈ s i then a i else 0))

/-- The compiler agrees exactly with literal monomial evaluation. -/
theorem eval_compile {I : Type*} [Fintype I] (s : I → Finset ℕ) (n : ℕ)
    (a : I → ℝ) (z : Fin n → ℝ) :
    GaussianMultiaffine.eval n (compile s n a) (pack n z) =
      ∑ i, a i * ∏ j : Fin n, if (j : ℕ) ∈ s i then z j else 1 := by
  classical
  induction n generalizing a with
  | zero => simp [compile, GaussianMultiaffine.eval]
  | succ n ih =>
    simp only [compile, pack, GaussianMultiaffine.eval, ih, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.prod_univ_castSucc]
    by_cases hi : n ∈ s i <;> simp [hi, mul_assoc]

/-- Damping of a compiled polynomial scales its literal independent coordinates. -/
theorem damped_pack (c : ℝ) (n : ℕ) (f : GaussianMultiaffine.Polynomial n)
    (z : Fin n → ℝ) :
    GaussianMultiaffine.damped c n f (pack n z) =
      GaussianMultiaffine.eval n f (pack n (fun j ↦ c * z j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [GaussianMultiaffine.damped, GaussianMultiaffine.eval, pack, ih]
    ring

/-- Sharp real-p contraction for literal finite signed squarefree monomial sums. -/
theorem eLpNorm_scaled_le {I : Type*} [Fintype I] (s : I → Finset ℕ) (n : ℕ)
    (a : I → ℝ) (p : ℝ) (hp : 2 ≤ p) (c : ℝ) (hc : (p - 1) * c ^ 2 ≤ 1) :
    eLpNorm (fun z : Fin n → ℝ ↦
      ∑ i, a i * ∏ j : Fin n, if (j : ℕ) ∈ s i then c * z j else 1)
        (ENNReal.ofReal p) (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      eLpNorm (fun z : Fin n → ℝ ↦
        ∑ i, a i * ∏ j : Fin n, if (j : ℕ) ∈ s i then z j else 1)
          2 (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) := by
  have h := GaussianMultiaffine.eLpNorm_damped_comp_le p hp c hc n (compile s n a)
    (pack n) (measurePreserving_pack n).hasLaw
  simpa only [Function.comp_def, damped_pack, eval_compile] using h

end PAM.GaussianSquarefree
