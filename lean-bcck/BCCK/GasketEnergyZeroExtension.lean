module
public import BCCK.GasketInfiniteEnergyDomain
public import BCCK.GasketHarmonicApproximation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Zero extension from an original compact copy -/

@[expose] public section
open Filter Function MeasureTheory
open Set hiding inclusion
open scoped BigOperators ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyZeroExtension
open GasketCompactSet GasketAddresses GasketDilationSpace GasketInfinitePaths
open GasketCellGluing GasketEnergyLimit GasketContinuousEnergy GasketNormalizedMeasure

local notation "E" => GasketInfiniteEnergy.energy

theorem inclusion_injective : Injective inclusion :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : Space ↦ z.val) h)

theorem step_position (n : ℕ) (x : Compact) :
    dilation ((n:ℤ)+1) (inclusion (cell 0 x)) = dilation (n:ℤ) (inclusion x) := by
  apply Subtype.ext
  change (2:ℝ)^((n:ℤ)+1) • map 0 x.val = (2:ℝ)^(n:ℤ) • x.val
  rw [map_zero, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one,
    smul_smul, mul_assoc, show (2:ℝ)*(1/2)=1 by norm_num, mul_one]

/-- Compact functions that vanish where their copy attaches to the next larger copy. -/
def BoundaryZero := {v : C(Compact,ℝ) // v (corner 1) = 0 ∧ v (corner 2) = 0}

/-- The function on child zero and zero on both other children. -/
def child (v : BoundaryZero) (i : Fin 3) : C(Compact,ℝ) := if i = 0 then v.val else 0

theorem child_agree (v : BoundaryZero) (i j : Fin 3) :
    child v i (corner j) = child v j (corner i) := by
  fin_cases i <;> fin_cases j <;> simp [child,v.property.1,v.property.2]

/-- View a boundary-zero compact function in the next larger copy. -/
def expand (v : BoundaryZero) : BoundaryZero :=
  ⟨glue (child v) (child_agree v), by
    constructor
    · have h : cell 1 (corner 1) = corner 1 :=
        Subtype.ext (GasketCellEnergy.map_vertex_self 1)
      rw [← h,glue_cell]
      simp [child]
    · have h : cell 2 (corner 2) = corner 2 :=
        Subtype.ext (GasketCellEnergy.map_vertex_self 2)
      rw [← h,glue_cell]
      simp [child]⟩

theorem expand_cell (v : BoundaryZero) (i : Fin 3) (x : Compact) :
    (expand v).val (cell i x) = child v i x := glue_cell (child v) (child_agree v) i x

/-- The normalized compact energy of the expanded function gains precisely one factor of 5/3. -/
theorem expand_energy (v : BoundaryZero) :
    formEnergy (expand v).val = ENNReal.ofReal (5/3:ℝ) * formEnergy v.val := by
  change formEnergy (glue (child v) (child_agree v)) = _
  rw [GasketHarmonicApproximation.glue_energy]
  simp only [Fin.sum_univ_three,child]
  have hz : formEnergy (0 : C(Compact,ℝ)) = 0 := by
    rw [formEnergy,← limitEnergy_const 0]
    apply GasketInfiniteEnergy.limit_congr
    intro x hx
    exact planeVersion_at 0 ⟨x,hx⟩
  simp [hz]

/-- The values induced by a compact function on each of the expanding copies. -/
def lift (v : BoundaryZero) : ℕ → BoundaryZero
  | 0 => v
  | n+1 => expand (lift v n)

theorem lift_energy (v : BoundaryZero) (n : ℕ) :
    formEnergy (lift v n).val = ENNReal.ofReal ((5/3:ℝ)^n) * formEnergy v.val := by
  induction n with
  | zero => simp [lift]
  | succ n ih =>
    rw [lift,expand_energy,ih,← mul_assoc,← ENNReal.ofReal_mul (by norm_num),pow_succ']

theorem lift_outside (v : BoundaryZero) (n : ℕ) (x : Compact)
    (hx : dilation (n:ℤ) (inclusion x) ∉ range inclusion) : (lift v n).val x = 0 := by
  induction n generalizing x with
  | zero =>
    exfalso
    apply hx
    exact ⟨x,Subtype.ext (by simp [dilation])⟩
  | succ n ih =>
    obtain ⟨⟨i,y⟩,he⟩ := cover_surjective x
    change cell i y = x at he
    subst x
    rw [lift,expand_cell]
    by_cases hi : i = 0
    · subst i
      have hp : dilation (n:ℤ) (inclusion y) ∉ range inclusion := by
        simpa only [Nat.cast_succ,step_position] using hx
      simpa [child] using ih y hp
    · simp [child,hi]

theorem iterate_position (n : ℕ) (y : Compact) :
    dilation (n:ℤ) (inclusion ((fun q : Compact ↦ cell 0 q)^[n] y)) = inclusion y := by
  induction n with
  | zero => apply Subtype.ext; simp [dilation]
  | succ k hk => rw [Function.iterate_succ_apply',Nat.cast_succ,step_position,hk]

theorem lift_inside (v : BoundaryZero) (n : ℕ) (x y : Compact)
    (h : dilation (n:ℤ) (inclusion x) = inclusion y) : (lift v n).val x = v.val y := by
  induction n generalizing x y with
  | zero =>
    have h0 : dilation ((0:ℕ):ℤ) (inclusion x) = inclusion x := by
      apply Subtype.ext
      simp [dilation]
    exact congrArg v.val (inclusion_injective (h0.symm.trans h))
  | succ n ih =>
    let z : Compact := (fun q : Compact ↦ cell 0 q)^[n] y
    have hz : dilation (n:ℤ) (inclusion z) = inclusion y := iterate_position n y
    have hx : x = cell 0 z := by
      apply inclusion_injective
      apply (dilation ((n+1:ℕ):ℤ)).injective
      rw [h,Nat.cast_succ,step_position,hz]
    rw [hx,lift,expand_cell]
    simpa [child] using ih z y hz

/-- Literal extension with value zero off the embedded original compact gasket. -/
def byZero (v : BoundaryZero) : Space → ℝ := Function.extend inclusion v.val (fun _ ↦ 0)

theorem byZero_inclusion (v : BoundaryZero) (y : Compact) :
    byZero v (inclusion y) = v.val y := inclusion_injective.extend_apply _ _ _

theorem byZero_outside (v : BoundaryZero) (x : Space) (hx : x ∉ range inclusion) :
    byZero v x = 0 := by
  exact Function.extend_apply' _ _ _ hx

theorem byZero_pullback (v : BoundaryZero) (n : ℕ) (x : Compact) :
    byZero v (dilation (n:ℤ) (inclusion x)) = (lift v n).val x := by
  by_cases hx : dilation (n:ℤ) (inclusion x) ∈ range inclusion
  · obtain ⟨y,hy⟩ := hx
    rw [← hy,byZero_inclusion,lift_inside v n x y hy.symm]
  · rw [byZero_outside v _ hx,lift_outside v n x hx]

theorem continuous_byZero (v : BoundaryZero) : Continuous (byZero v) :=
  GasketInfiniteEnergyClosed.continuous_of_restrictions _ (fun n ↦ ⟨(lift v n).val,byZero_pullback v n⟩)

theorem compactSupport_byZero (v : BoundaryZero) : HasCompactSupport (byZero v) := by
  have hc : IsCompact (range inclusion) :=
    isCompact_range lipschitz_inclusion.continuous
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hy
  exact hx (byZero_outside v x hy)

theorem energy_byZero (v : BoundaryZero) : E (byZero v) = formEnergy v.val := by
  rw [GasketInfiniteEnergy.energy_eq_nat]
  have h (n : ℕ) : GasketInfiniteEnergy.onCopy (byZero v) (n:ℤ) = formEnergy v.val := by
    have he : limitEnergy (GasketInfiniteEnergy.sample (byZero v) (n:ℤ)) =
        formEnergy (lift v n).val := by
      apply GasketInfiniteEnergy.limit_congr
      intro x hx
      let y : Compact := ⟨x,hx⟩
      change GasketInfiniteEnergy.sample (byZero v) (n:ℤ) y.val = planeVersion (lift v n).val y.val
      rw [GasketInfiniteEnergy.sample_at,planeVersion_at,byZero_pullback]
    unfold GasketInfiniteEnergy.onCopy
    rw [he,lift_energy,zpow_natCast,← mul_assoc,← ENNReal.ofReal_mul (by positivity),← mul_pow,
      show (3/5:ℝ)*(5/3)=1 by norm_num,one_pow,ENNReal.ofReal_one,one_mul]
  simp only [h,ciSup_const]

end BCCK.GasketEnergyZeroExtension
