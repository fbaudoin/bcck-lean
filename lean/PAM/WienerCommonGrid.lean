module

public import PAM.WienerPolynomialLp
public import PAM.OrderedWienerRefinement

/-!
# One common grid for actual signed mixed-order chronological presentations

Refinement is literal pointwise algebra. Every selected cell occurs at most once in each term.
Scalar constants, empty supports, zero-length intervals and arbitrary real damping are included.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PAM.WienerCommonGrid

variable {V : Type*}

/-- The order of a scalar or chronological presentation atom. -/
def degree : WienerMehlerCompletion.Index V → ℕ
  | none => 0
  | some k => k.1

/-- Only the endpoints actually used by an atom enter its grid. -/
def endpoints : WienerMehlerCompletion.Index V → Finset ℝ≥0
  | none => ∅
  | some k => (Finset.range k.1).image k.2.left ∪ (Finset.range k.1).image k.2.right

/-- A whole finite mixed-order presentation has one common strictly ordered endpoint grid. -/
theorem exists_common_grid (S : Finset (WienerMehlerCompletion.Index V)) :
    ∃ (m : ℕ) (t : ℕ → ℝ≥0), StrictMonoOn t (Iic m) ∧
      ∀ n R, some (n, R) ∈ S → ∀ i < n,
        (∃ k ≤ m, t k = R.left i) ∧ (∃ k ≤ m, t k = R.right i) := by
  classical
  obtain ⟨m, t, ht, hS⟩ := CommonTimeRefinement.exists_grid (S.biUnion endpoints)
  refine ⟨m, t, ht, ?_⟩
  intro n R hR i hi
  constructor <;> apply hS <;> apply Finset.mem_biUnion.mpr
  · exact ⟨some (n, R), hR, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)⟩
  · exact ⟨some (n, R), hR, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)⟩

/-- The unused grid tail can be made monotone without changing any used endpoint. -/
theorem exists_monotone_common_grid (S : Finset (WienerMehlerCompletion.Index V)) :
    ∃ (m : ℕ) (t : ℕ → ℝ≥0), Monotone t ∧ StrictMonoOn t (Iic m) ∧
      ∀ n R, some (n, R) ∈ S → ∀ i < n,
        (∃ k ≤ m, t k = R.left i) ∧ (∃ k ≤ m, t k = R.right i) := by
  obtain ⟨m, t, ht, hend⟩ := exists_common_grid S
  refine ⟨m, fun k ↦ t (min k m), OrderedWienerRefinement.monotone_gridExtension ht,
    ?_, ?_⟩
  · intro i hi j hj hij
    simpa only [min_eq_left (mem_Iic.mp hi), min_eq_left (mem_Iic.mp hj)] using
      ht hi hj hij
  · intro n R hR i hi
    obtain ⟨⟨p, hp, ha⟩, ⟨q, hq, hb⟩⟩ := hend n R hR i hi
    exact ⟨⟨p, hp, by simpa only [min_eq_left hp] using ha⟩,
      ⟨q, hq, by simpa only [min_eq_left hq] using hb⟩⟩

/-- Choices of one contained grid cell for each chronological slot. -/
abbrev Selections (m : ℕ) (t : ℕ → ℝ≥0) (n : ℕ)
    (R : OrderedWienerCompletion.Rectangle V) :=
  ∀ i : Fin n, {j // j ∈ (Finset.range m).filter
    (fun j ↦ R.left i ≤ t j ∧ t (j + 1) ≤ R.right i)}

/-- The refined algebraic atom evaluated on an arbitrary array of cell values. -/
def refinedAtom (m : ℕ) (t : ℕ → ℝ≥0) (X : ℕ → V → ℝ) :
    WienerMehlerCompletion.Index V → ℝ
  | none => 1
  | some k => ∑ a : Selections m t k.1 k.2, ∏ i : Fin k.1, X (a i).val (k.2.site i)

/-- Signed coefficients and all original orders are retained by common-grid refinement. -/
def refined (m : ℕ) (t : ℕ → ℝ≥0) (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (X : ℕ → V → ℝ) : ℝ := f.sum (fun k q ↦ q * refinedAtom m t X k)

/-- Values outside the used time cells and spatial sites do not affect an atom. -/
theorem refinedAtom_congr (m : ℕ) (t : ℕ → ℝ≥0) (X Y : ℕ → V → ℝ)
    (k : WienerMehlerCompletion.Index V)
    (h : ∀ n R, k = some (n, R) → ∀ i < n, ∀ j < m,
      X j (R.site i) = Y j (R.site i)) : refinedAtom m t X k = refinedAtom m t Y k := by
  classical
  cases k with
  | none => rfl
  | some k =>
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro i _
    exact h k.1 k.2 rfl i i.isLt (a i).val
      (Finset.mem_range.mp (Finset.mem_filter.mp (a i).property).1)

/-- Every selected term uses distinct time cells, regardless of its spatial sites. -/
theorem selections_strictMono {m n : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (R : OrderedWienerCompletion.Rectangle V)
    (a : Selections m t n R) : StrictMono (fun i : Fin n ↦ (a i).val) :=
  OrderedWienerRefinement.selected_cells_strictMono ht R.left R.right
    (fun i j hij _ ↦ R.separated i j hij) a

/-- Each refined atom is homogeneous in the cell array, including degree zero. -/
theorem refinedAtom_scale (m : ℕ) (t : ℕ → ℝ≥0) (c : ℝ) (X : ℕ → V → ℝ)
    (k : WienerMehlerCompletion.Index V) :
    refinedAtom m t (fun j y ↦ c * X j y) k = c ^ degree k * refinedAtom m t X k := by
  classical
  cases k with
  | none => simp [refinedAtom, degree]
  | some k =>
    simp only [refinedAtom, degree, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The actual unquotiented scalar or chronological atom. -/
def atomValue : WienerMehlerCompletion.Index V → Ω → ℝ
  | none => fun _ ↦ 1
  | some k => OrderedWienerRectangles.word N k.2.left k.2.right k.2.site k.1

omit [μ.IsComplete] in
/-- Refinement equals the original actual atom pointwise, before taking laws or L2 classes. -/
theorem refinedAtom_increment {m : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (k : WienerMehlerCompletion.Index V)
    (hend : ∀ n R, k = some (n, R) → ∀ i < n,
      (∃ j ≤ m, t j = R.left i) ∧ (∃ j ≤ m, t j = R.right i)) (ω : Ω) :
    refinedAtom m t (fun j y ↦ N.W (t (j + 1)) y ω - N.W (t j) y ω) k =
      atomValue N k ω := by
  cases k with
  | none => rfl
  | some k =>
    exact (OrderedWienerRefinement.word_eq_sum_cells N ht k.2.left k.2.right k.2.site
      (fun i hi ↦ (hend k.1 k.2 rfl i hi).1)
      (fun i hi ↦ (hend k.1 k.2 rfl i hi).2) (fun i _ ↦ k.2.ordered i) ω).symm

/-- The literal atom is an a.e. representative of its existing actual L2 class. -/
theorem atom_ae (k : WienerMehlerCompletion.Index V) :
    (WienerMehlerCompletion.atom N k : Ω → ℝ) =ᵐ[μ] atomValue N k := by
  cases k with
  | none => exact OrderedWienerFull.constant_ae_eq N 1
  | some k =>
    exact OrderedWienerLinear.wordLp_ae_eq N
      k.2.left k.2.right k.2.ordered k.2.separated k.1 k.2.site

/-- The common-grid polynomial represents the entire original L2 presentation. -/
theorem presentation_ae_refined {m : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (hend : ∀ n R, some (n, R) ∈ f.support → ∀ i < n,
      (∃ j ≤ m, t j = R.left i) ∧ (∃ j ≤ m, t j = R.right i)) :
    (WienerMehlerCompletion.presentation N f : Ω → ℝ) =ᵐ[μ]
      (fun ω ↦ refined m t f (fun j y ↦ N.W (t (j + 1)) y ω - N.W (t j) y ω)) := by
  classical
  have he (k) (hk : k ∈ f.support) := refinedAtom_increment N ht k
    (fun n R he i hi ↦ hend n R (he ▸ hk) i hi)
  have ha (k) : (fun ω ↦ (f k • WienerMehlerCompletion.atom N k) ω) =ᵐ[μ]
      (fun ω ↦ f k * atomValue N k ω) := by
    filter_upwards [Lp.coeFn_smul (f k) (WienerMehlerCompletion.atom N k), atom_ae N k]
      with ω hs hk
    rw [hs]
    exact congrArg (f k * ·) hk
  simp only [WienerMehlerCompletion.presentation, Finsupp.linearCombination_apply, Finsupp.sum]
  filter_upwards [Lp.coeFn_fun_finsetSum f.support
    (fun k ↦ f k • WienerMehlerCompletion.atom N k),
    eventuallyEq_sum (s := f.support) (fun k _ ↦ ha k)] with ω hs hh
  simp only [Finset.sum_apply] at hh
  rw [hs, hh]
  exact Finset.sum_congr rfl (fun k hk ↦ congrArg (f k * ·) (he k hk ω).symm)

/-- Copied averaging has the literal homogeneous coefficient on every atom. -/
theorem integral_mixedAtom (r : ℝ≥0) (ω : Ω) (k : WienerMehlerCompletion.Index V) :
    (∫ z, WienerMehlerCompletion.mixedAtom N r ω z k ∂μ) =
      Real.exp (-(r : ℝ)) ^ degree k * atomValue N k ω := by
  have := N.gaussian.isProbabilityMeasure
  cases k with
  | none => simp [WienerMehlerCompletion.mixedAtom, degree, atomValue]
  | some k => exact WienerMehlerPolynomial.integral_mixedWord N k.2 _ _ ω k.1

/-- Spectral damping agrees exactly with scaling the common-grid cell array. -/
theorem damping_presentation_ae_refined (G : LocallyFiniteGraph.WeightedGraph V)
    (r : ℝ≥0) {m : ℕ} {t : ℕ → ℝ≥0} (ht : StrictMonoOn t (Iic m))
    (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (hend : ∀ n R, some (n, R) ∈ f.support → ∀ i < n,
      (∃ j ≤ m, t j = R.left i) ∧ (∃ j ≤ m, t j = R.right i)) :
    (WienerDamping.damping G N r (WienerMehlerCompletion.presentation N f) : Ω → ℝ) =ᵐ[μ]
      (fun ω ↦ refined m t f (fun j y ↦ Real.exp (-(r : ℝ)) *
        (N.W (t (j + 1)) y ω - N.W (t j) y ω))) := by
  classical
  have := N.gaussian.isProbabilityMeasure
  refine (WienerMehlerCompletion.damping_presentation_ae N G r f).trans ?_
  apply Filter.Eventually.of_forall
  intro ω
  simp only [WienerMehlerCompletion.mixed, Finsupp.sum, refined]
  rw [integral_finsetSum _ (fun k _ ↦
    Integrable.const_mul
      ((WienerPolynomialLp.memLp_mixedAtom N r ω k 1 (by norm_num)).integrable le_rfl) (f k))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_const_mul, integral_mixedAtom, refinedAtom_scale]
  congr 2
  exact (refinedAtom_increment N ht k
    (fun n R he i hi ↦ hend n R (he ▸ hk) i hi) ω).symm

end PAM.WienerCommonGrid
