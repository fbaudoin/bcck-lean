module
public import BCCK.GaussianFiniteBlockZero
public import PAM.GaussianSquarefree

/-! # Fin-indexed coordinates of the exact finite Gaussian block criterion

The existing actual Gaussian packing has a proved measurable inverse and
commutes with literal coordinate mixing. Thus the finite-block zero criterion
transfers to the Fin-indexed coordinate restrictions of a sequence, without a
new distribution or a supplied zero-event identity.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianFiniteCoordinates
local notation "pack" => PAM.GaussianSquarefree.pack
local notation "Γ" => (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))

/-- The literal inverse coordinate reading of the existing finite Gaussian packing. -/
def unpack : (n : ℕ) → GaussianFiniteBlockZero.Space n → Fin n → ℝ
  | 0, _, i => Fin.elim0 i
  | n+1, x, i => Fin.lastCases x.2 (fun j ↦ unpack n x.1 j) i

/-- The inverse finite coordinate reading is measurable. -/
theorem measurable_unpack (n : ℕ) : Measurable (unpack n) := by
  induction n with
  | zero => exact measurable_pi_iff.mpr (fun i ↦ Fin.elim0 i)
  | succ n ih =>
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [unpack, Fin.lastCases_last] using
        (measurable_snd : Measurable (Prod.snd : GaussianFiniteBlockZero.Space n × ℝ → ℝ))
    · simpa only [unpack, Fin.lastCases_castSucc, Function.comp_def] using
        (measurable_pi_apply j).comp (ih.comp measurable_fst)

/-- The inverse retains every original finite coordinate, including the empty family. -/
theorem unpack_pack (n : ℕ) (x : Fin n → ℝ) : unpack n (pack n x) = x := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [unpack, Fin.lastCases_last, PAM.GaussianSquarefree.pack]
    · simpa only [unpack, Fin.lastCases_castSucc, PAM.GaussianSquarefree.pack] using
        congrFun (ih (fun j ↦ x j.castSucc)) j

/-- Existing Gaussian packing commutes with the literal componentwise mixture. -/
theorem pack_mix (a : ℝ) (n : ℕ) (x z : Fin n → ℝ) :
    GaussianFiniteBlockZero.mix a n (pack n x) (pack n z) =
      pack n (PAM.GaussianMehler.mixPi a (x,z)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (GaussianFiniteBlockZero.mix a n (pack n (fun j ↦ x j.castSucc))
      (pack n (fun j ↦ z j.castSucc)), _) = (_, _)
    congr 1
    exact ih (fun j ↦ x j.castSucc) (fun j ↦ z j.castSucc)

private theorem lintegral_pack (n : ℕ) (f : GaussianFiniteBlockZero.Space n → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ y, f y ∂GaussianFiniteBlockZero.law n) = ∫⁻ z, f (pack n z) ∂Γ n := by
  change (∫⁻ y, f y ∂PAM.GaussianMultiaffine.law n) = _
  rw [← (PAM.GaussianSquarefree.measurePreserving_pack n).map_eq,
    lintegral_map hf (PAM.GaussianSquarefree.measurePreserving_pack n).measurable]

/-- Exact zero events in the standard Fin-indexed coordinates used by product restrictions. -/
theorem lintegral_mix_eq_zero_iff (a : ℝ) (ha : |a| < 1) (n : ℕ)
    (x : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (PAM.GaussianMehler.mixPi a (x,z)) ∂Γ n) = 0 ↔
      (∫⁻ z, f z ∂Γ n) = 0 := by
  have hg := GaussianFiniteBlockZero.lintegral_mix_eq_zero_iff a ha n (pack n x)
    (f ∘ unpack n) (hf.comp (measurable_unpack n))
  have hl : (∫⁻ z, f (unpack n (GaussianFiniteBlockZero.mix a n (pack n x) z))
      ∂GaussianFiniteBlockZero.law n) =
      ∫⁻ z, f (PAM.GaussianMehler.mixPi a (x,z)) ∂Γ n := by
    have he := lintegral_pack n
      (fun z ↦ f (unpack n (GaussianFiniteBlockZero.mix a n (pack n x) z)))
      ((hf.comp (measurable_unpack n)).comp
        (GaussianFiniteBlockZero.measurable_mix a n (pack n x)))
    simpa only [pack_mix, unpack_pack] using he
  have hr : (∫⁻ z, f (unpack n z) ∂GaussianFiniteBlockZero.law n) =
      ∫⁻ z, f z ∂Γ n := by
    have he := lintegral_pack n (fun z ↦ f (unpack n z)) (hf.comp (measurable_unpack n))
    simpa only [unpack_pack] using he
  change (∫⁻ z, f (unpack n (GaussianFiniteBlockZero.mix a n (pack n x) z))
    ∂GaussianFiniteBlockZero.law n) = 0 ↔
      (∫⁻ z, f (unpack n z) ∂GaussianFiniteBlockZero.law n) = 0 at hg
  rw [hl, hr] at hg
  exact hg

end BCCK.GaussianFiniteCoordinates
