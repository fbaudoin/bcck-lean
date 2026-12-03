module

public import PAM.GaussianAffineTensor

/-!
# Sharp real-p contraction for finite multiaffine Gaussian polynomials

Each recursive coordinate is an independent standard Gaussian. Scalar constants form order zero.
The dimension-independent estimate is proved by tensorization, not assumed on the polynomials.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace PAM.GaussianMultiaffine

/-- The recursively ordered independent-coordinate sample space. -/
@[reducible] def Space : ℕ → Type
  | 0 => Unit
  | n + 1 => Space n × ℝ

/-- The literal product measurable structure. -/
instance measurableSpace : (n : ℕ) → MeasurableSpace (Space n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n + 1 => MeasurableSpace.prod (measurableSpace n) inferInstance

/-- The independent standard Gaussian product law, with a scalar base point. -/
def law : (n : ℕ) → Measure (Space n)
  | 0 => Measure.dirac ()
  | n + 1 => (law n).prod (gaussianReal 0 1)

instance isProbabilityMeasure_law (n : ℕ) : IsProbabilityMeasure (law n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac ())
    infer_instance
  | succ n ih =>
    change IsProbabilityMeasure ((law n).prod (gaussianReal 0 1))
    infer_instance

/-- A multiaffine polynomial is a constant or an affine extension in the next coordinate. -/
@[reducible] def Polynomial : ℕ → Type
  | 0 => ℝ
  | n + 1 => Polynomial n × Polynomial n

/-- Literal polynomial evaluation; no Gaussian random variable is a formal indeterminate. -/
def eval : (n : ℕ) → Polynomial n → Space n → ℝ
  | 0, a, _ => a
  | n + 1, f, z => eval n f.1 z.1 + eval n f.2 z.1 * z.2

/-- Damping scales each selected Gaussian coordinate by c and preserves constants. -/
def damped (c : ℝ) : (n : ℕ) → Polynomial n → Space n → ℝ
  | 0, a, _ => a
  | n + 1, f, z => damped c n f.1 z.1 + c * damped c n f.2 z.1 * z.2

/-- Every literal multiaffine polynomial has all finite moments. -/
theorem memLp_eval (n : ℕ) (f : Polynomial n) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (eval n f) q (law n) := by
  induction n generalizing q with
  | zero =>
    have : IsProbabilityMeasure (law 0) := isProbabilityMeasure_law 0
    exact memLp_const f
  | succ n ih =>
    exact GaussianAffineTensor.memLp_affine_prod
      (fun q hq ↦ ih f.1 q hq) (fun q hq ↦ ih f.2 q hq) q hq

/-- Arbitrary real damping preserves finite-moment admissibility. -/
theorem memLp_damped (c : ℝ) (n : ℕ) (f : Polynomial n) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (damped c n f) q (law n) := by
  induction n generalizing q with
  | zero =>
    have : IsProbabilityMeasure (law 0) := isProbabilityMeasure_law 0
    exact memLp_const f
  | succ n ih =>
    exact GaussianAffineTensor.memLp_affine_prod
      (fun q hq ↦ ih f.1 q hq) (fun q hq ↦ (ih f.2 q hq).const_mul c) q hq

/-- Real L2 norm squared is the actual second moment. -/
theorem lpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : lpNorm f 2 μ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg (fun x ↦ sq_nonneg (f x)))]

/-- Exact orthogonal L2 splitting when a fresh Gaussian coordinate is added. -/
theorem normSquare_eval_succ (n : ℕ) (f : Polynomial (n + 1)) :
    lpNorm (eval (n + 1) f) 2 (law (n + 1)) ^ 2 =
      lpNorm (eval n f.1) 2 (law n) ^ 2 + lpNorm (eval n f.2) 2 (law n) ^ 2 := by
  rw [lpNorm_two_sq (memLp_eval (n + 1) f 2 (by norm_num)),
    lpNorm_two_sq (memLp_eval n f.1 2 (by norm_num)),
    lpNorm_two_sq (memLp_eval n f.2 2 (by norm_num))]
  have hi : Integrable (fun z ↦ eval (n + 1) f z ^ 2) (law (n + 1)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_eval (n + 1) f 2 (by norm_num)).integrable_norm_pow (by norm_num : 2 ≠ 0)
  change (∫ z, (eval n f.1 z.1 + eval n f.2 z.1 * z.2) ^ 2
    ∂(law n).prod (gaussianReal 0 1)) = _
  change Integrable (fun z : Space n × ℝ ↦ (eval n f.1 z.1 + eval n f.2 z.1 * z.2) ^ 2)
    ((law n).prod (gaussianReal 0 1)) at hi
  rw [integral_prod _ hi]
  have hId : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by simp⟩
  calc
    _ = ∫ x, eval n f.1 x ^ 2 + eval n f.2 x ^ 2 ∂law n := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x ↦ by
        simpa only [id_eq, NNReal.coe_one, mul_one] using
          GaussianAffineLaw.integral_affine_sq hId (eval n f.1 x) (eval n f.2 x))
    _ = _ := integral_add
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_eval n f.1 2 (by norm_num)).integrable_norm_pow (by norm_num : 2 ≠ 0))
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_eval n f.2 2 (by norm_num)).integrable_norm_pow (by norm_num : 2 ≠ 0))

/-- Sharp dimension-independent real-p contraction on every finite multiaffine polynomial. -/
theorem lpNorm_damped_sq_le (p : ℝ) (hp : 2 ≤ p) (c : ℝ)
    (hc : (p - 1) * c ^ 2 ≤ 1) (n : ℕ) (f : Polynomial n) :
    lpNorm (damped c n f) (ENNReal.ofReal p) (law n) ^ 2 ≤
      lpNorm (eval n f) 2 (law n) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  induction n with
  | zero =>
    change lpNorm (fun _ : Unit ↦ f) (ENNReal.ofReal p) (Measure.dirac ()) ^ 2 ≤
      lpNorm (fun _ : Unit ↦ f) 2 (Measure.dirac ()) ^ 2
    rw [lpNorm_const' (ne_of_gt (ENNReal.ofReal_pos.mpr hp0)) (by simp),
      lpNorm_const' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    simp
  | succ n ih =>
    have h := GaussianAffineTensor.lpNorm_affine_prod_sq_le
      (fun q hq ↦ memLp_damped c n f.1 q hq)
      (fun q hq ↦ (memLp_damped c n f.2 q hq).const_mul c) p hp
    change lpNorm (damped c (n + 1) f) (ENNReal.ofReal p) (law (n + 1)) ^ 2 ≤ _ at h
    have hscale : lpNorm (fun x ↦ c * damped c n f.2 x) (ENNReal.ofReal p) (law n) =
        |c| * lpNorm (damped c n f.2) (ENNReal.ofReal p) (law n) := by
      simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm, Real.norm_eq_abs] using
        lpNorm_const_smul (p := ENNReal.ofReal p) c (damped c n f.2) (law n)
    rw [hscale] at h
    have hg := ih f.1
    have hh := ih f.2
    rw [normSquare_eval_succ]
    have hcoef : 0 ≤ (p - 1) * c ^ 2 := mul_nonneg hp1 (sq_nonneg c)
    have hscaled := mul_le_mul_of_nonneg_left hh hcoef
    have hcoefbound := mul_le_mul_of_nonneg_right hc
      (sq_nonneg (lpNorm (eval n f.2) 2 (law n)))
    simp only [mul_pow, sq_abs] at h
    nlinarith

/-- The real Lp norm comparison follows from the proved squared-norm estimate. -/
theorem lpNorm_damped_le (p : ℝ) (hp : 2 ≤ p) (c : ℝ)
    (hc : (p - 1) * c ^ 2 ≤ 1) (n : ℕ) (f : Polynomial n) :
    lpNorm (damped c n f) (ENNReal.ofReal p) (law n) ≤ lpNorm (eval n f) 2 (law n) :=
  (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp (lpNorm_damped_sq_le p hp c hc n f)

/-- The same sharp comparison in the extended Lp seminorm, with finiteness proved. -/
theorem eLpNorm_damped_le (p : ℝ) (hp : 2 ≤ p) (c : ℝ)
    (hc : (p - 1) * c ^ 2 ≤ 1) (n : ℕ) (f : Polynomial n) :
    eLpNorm (damped c n f) (ENNReal.ofReal p) (law n) ≤
      eLpNorm (eval n f) 2 (law n) := by
  apply (ENNReal.toReal_le_toReal
    (memLp_damped c n f (ENNReal.ofReal p) (by simp)).eLpNorm_ne_top
    (memLp_eval n f 2 (by norm_num)).eLpNorm_ne_top).mp
  simpa only [toReal_eLpNorm] using lpNorm_damped_le p hp c hc n f

/-- A proved actual product-Gaussian law transports this finite-polynomial bound to a sample space.
The law is an input representation; no norm comparison is supplied as a hypothesis. -/
theorem eLpNorm_damped_comp_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (p : ℝ) (hp : 2 ≤ p) (c : ℝ) (hc : (p - 1) * c ^ 2 ≤ 1)
    (n : ℕ) (f : Polynomial n) (Y : A → Space n) (hY : HasLaw Y (law n) μ) :
    eLpNorm (damped c n f ∘ Y) (ENNReal.ofReal p) μ ≤
      eLpNorm (eval n f ∘ Y) 2 μ := by
  have he₁ := eLpNorm_map_measure (p := ENNReal.ofReal p)
    (hY.map_eq.symm ▸ (memLp_damped c n f (ENNReal.ofReal p) (by simp)).aestronglyMeasurable)
    hY.aemeasurable
  have he₂ := eLpNorm_map_measure (p := 2)
    (hY.map_eq.symm ▸ (memLp_eval n f 2 (by norm_num)).aestronglyMeasurable) hY.aemeasurable
  rw [hY.map_eq] at he₁ he₂
  rw [← he₁, ← he₂]
  exact eLpNorm_damped_le p hp c hc n f

end PAM.GaussianMultiaffine
