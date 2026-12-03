module
public import BCCK.BoundedRestartContraction
public import BCCK.TimeWeightedWhiteFiniteTerm

/-! The exact finite-window bounded-second-moment field for a random restart. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.BoundedRestartField

variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]

/-- A jointly measurable adapted field, represented by zero up to the restart time. -/
structure Field (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (a b : ℝ) where
  value : (ℝ × Ω) × X → ℝ
  measurable_value : Measurable value
  adapted_value : ∀ t x, AEStronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ value ((t,ω),x)) P
  zero_before : ∀ (t : ℝ), t ≤ a → ∀ ω x, value ((t,ω),x) = 0
  square_memLp : ∀ t ∈ Ioc a b, ∀ x, MemLp (fun ω ↦ value ((t,ω),x)) 2 P
  bounded_second : ∃ L ≥ 0, ∀ t ∈ Ioc a b, ∀ x,
    (∫ ω, value ((t,ω),x)^2 ∂P) ≤ L

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ}

/-- Original random heat action at a strictly positive elapsed time. -/
def heatInitial (μ : Measure X) (p : ℝ → X → X → ℝ)
    (g : X × Ω → ℝ) (a t : ℝ) (x : X) (ω : Ω) : ℝ :=
  ∫ y, p (t-a) x y * g (y,ω) ∂μ

/-- Difference remains in the same original bounded class with no profile sign restriction. -/
def sub (u v : Field (X := X) P ℱ a b) : Field (X := X) P ℱ a b where
  value := fun q ↦ u.value q - v.value q
  measurable_value := u.measurable_value.sub v.measurable_value
  adapted_value := fun t x ↦ (u.adapted_value t x).sub (v.adapted_value t x)
  zero_before := fun t ht ω x ↦ by rw [u.zero_before t ht,v.zero_before t ht,sub_self]
  square_memLp := fun t ht x ↦ (u.square_memLp t ht x).sub (v.square_memLp t ht x)
  bounded_second := by
    obtain ⟨A,hA,hu⟩ := u.bounded_second
    obtain ⟨B,hB,hv⟩ := v.bounded_second
    refine ⟨2*(A+B),by positivity,?_⟩
    intro t ht x
    let f : Ω → ℝ := fun ω ↦ u.value ((t,ω),x)
    let g : Ω → ℝ := fun ω ↦ v.value ((t,ω),x)
    have hF := (u.square_memLp t ht x).integrable_sq
    have hG := (v.square_memLp t ht x).integrable_sq
    have hdiff := ((u.square_memLp t ht x).sub (v.square_memLp t ht x)).integrable_sq
    change (∫ ω, (f ω-g ω)^2 ∂P) ≤ _
    calc
      _ ≤ ∫ ω, 2*(f ω^2+g ω^2) ∂P := integral_mono hdiff ((hF.add hG).const_mul 2)
        (fun ω ↦ by
          change (f ω-g ω)^2 ≤ 2*(f ω^2+g ω^2)
          nlinarith only [sq_nonneg (f ω+g ω)])
      _ = 2*((∫ ω, f ω^2 ∂P)+(∫ ω, g ω^2 ∂P)) := by
        rw [integral_const_mul]
        congr 1
        exact integral_add hF hG
      _ ≤ _ := by linarith [hu t ht x,hv t ht x]

end BCCK.BoundedRestartField
