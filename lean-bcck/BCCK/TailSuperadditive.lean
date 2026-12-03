module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Continuous-time Fekete on the actual tail domain -/
@[expose] public section
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace BCCK.TailSuperadditive

variable (f : ℝ → ℝ) (A : ℝ)
  (hadd : ∀ s t, A < s → A < t → f s+f t ≤ f (s+t))

include hadd in
/-- The bounded remainder lies in the same tail as every application of superadditivity. -/
theorem block_le (s r : ℝ) (hs : A < s) (hs0 : 0 ≤ s) (hr : A < r) (n : ℕ) :
    (n:ℝ)*f s+f r ≤ f ((n:ℝ)*s+r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : A < (n:ℝ)*s+r := hr.trans_le (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hs0))
    calc
      _ = f s + ((n:ℝ)*f s+f r) := by push_cast; ring
      _ ≤ f s + f ((n:ℝ)*s+r) := add_le_add le_rfl ih
      _ ≤ f (s+((n:ℝ)*s+r)) := hadd s _ hs hn
      _ = _ := by congr 1; push_cast; ring

/-- The rate is the supremum of the actual admissible finite-time slopes. -/
def rate : ℝ := sSup ((fun t : ℝ ↦ f t/t) '' Ioi A)

variable (hA : 1 ≤ A) (B U : ℝ) (hU : ∀ t > A, f t ≤ U*t+B)
  (hlocal : ∀ a b, A < a → a ≤ b → ∃ L : ℝ, ∀ t ∈ Icc a b, L ≤ f t)

include hA hU hadd hlocal in
/-- Local lower boundedness and an affine upper bound suffice on the whole actual tail. -/
theorem tendsto_rate : Tendsto (fun t ↦ f t/t) atTop (𝓝 (rate f A)) := by
  have hS : ((fun t : ℝ ↦ f t/t) '' Ioi A).Nonempty :=
    ⟨f (A+1)/(A+1), A+1, by simp, rfl⟩
  have hB : BddAbove ((fun t : ℝ ↦ f t/t) '' Ioi A) := by
    refine ⟨U+max B 0,?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht' : A < t := ht
    have ht0 := zero_lt_one.trans (hA.trans_lt ht')
    have hh : B ≤ max B 0*t :=
      (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right B 0) (hA.trans ht'.le))
    exact (div_le_iff₀ ht0).mpr (by nlinarith only [hU t ht',hh])
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d,⟨s,hs,rfl⟩,had⟩ := exists_lt_of_lt_csSup hS ha
    have hsA : A < s := hs
    have hs0 := zero_lt_one.trans (hA.trans_lt hsA)
    let G := A+1
    have hG : A < G := by simp [G]
    have hG0 : 0 ≤ G := by linarith
    obtain ⟨L,hL⟩ := hlocal G (G+s) hG (le_add_of_nonneg_right hs0.le)
    let E := |f s/s| * (G+s)+|L|
    have hlim : Tendsto (fun t : ℝ ↦ f s/s-E/t) atTop (𝓝 (f s/s)) := by
      have hz : Tendsto (fun t : ℝ ↦ E/t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa only [sub_zero] using tendsto_const_nhds.sub hz
    filter_upwards [hlim.eventually (lt_mem_nhds had),eventually_ge_atTop G] with t ht htG
    have ht0 : 0 < t := (zero_lt_one.trans (hA.trans_lt hG)).trans_le htG
    have htg : 0 ≤ t-G := sub_nonneg.mpr htG
    let n := ⌊(t-G)/s⌋₊
    let r := t-(n:ℝ)*s
    have hnl : (n:ℝ)*s ≤ t-G :=
      (le_div_iff₀ hs0).mp (Nat.floor_le (div_nonneg htg hs0.le))
    have hnu : t-G < ((n:ℝ)+1)*s := (div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one _)
    have hr₁ : G ≤ r := by dsimp [r]; linarith
    have hr₂ : r ≤ G+s := by dsimp [r]; linarith
    have hr0 := hG0.trans hr₁
    have hb := block_le f A hadd s r hsA hs0.le (hG.trans_le hr₁) n
    have he : (n:ℝ)*s+r = t := by dsimp [r]; ring
    rw [he] at hb
    have hlow := hL r ⟨hr₁,hr₂⟩
    have hrem := mul_le_mul_of_nonneg_right (le_abs_self (f s/s)) hr0
    have hrem' := mul_le_mul_of_nonneg_left hr₂ (abs_nonneg (f s/s))
    have hmul : (n:ℝ)*f s = f s/s*t-(f s/s)*r := by
      dsimp [r]
      field_simp
      ring
    rw [hmul] at hb
    apply ht.trans_le
    apply (le_div_iff₀ ht0).mpr
    have hex : (f s/s-E/t)*t = f s/s*t-E := by field_simp
    rw [hex]
    dsimp [E]
    linarith [neg_abs_le L]
  · intro b hb
    filter_upwards [eventually_gt_atTop A] with t ht
    exact (le_csSup hB ⟨t,ht,rfl⟩).trans_lt hb

end BCCK.TailSuperadditive
