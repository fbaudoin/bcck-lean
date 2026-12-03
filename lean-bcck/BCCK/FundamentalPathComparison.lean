module
public import BCCK.FundamentalKernel
public import BCCK.HeatChainComparison
public import Mathlib.Order.Fin.Tuple

/-! # The finite fundamental endpoint chain inherits the dilated heat decay -/
@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace BCCK.FundamentalPathComparison
open FundamentalKernel

variable {X : Type*}

theorem endpoint_times_strict {n : ℕ} (T : ℝ) (hT : 0 < T) (x y : X) (w : Fin n → ℝ × X)
    (hw : HeatChaosKernel.chronological (fun i ↦ (w i).1) T) :
    StrictMono (fun i ↦ (endpoints T x y w i).1) := by
  have hcons : StrictMono (Fin.cons (0:ℝ) (fun i ↦ (w i).1)) :=
    Fin.strictMono_cons.mpr ⟨fun i ↦ (hw.2 i).1,hw.1⟩
  refine Fin.strictMono_iff_lt_succ.mpr (fun i ↦ ?_)
  unfold endpoints
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]
    refine Fin.cases ?_ (fun j ↦ ?_) (Fin.last n)
    · simpa using hT
    · simpa only [Fin.cons_succ] using (hw.2 j).2
  · rw [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.snoc_castSucc]
    change (Prod.fst ∘ Fin.cons (0,y) w) j.castSucc < (Prod.fst ∘ Fin.cons (0,y) w) j.succ
    rw [Fin.comp_cons]
    exact hcons Fin.castSucc_lt_succ

variable [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (hsym : ∀ t x y, p t x y = p t y x)

local notation "q" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale q (c/2) C
local notation "B" => HeatProfileDilation.constant r q (c/2) c C

include hdw hc hC hl hu hsym in
/-- The finite path product has the exact endpoint exponent, uniformly in its number of segments. -/
theorem pathProduct_le {n : ℕ} (T : ℝ) (hT : 0 < T) (x y : X)
    (w : Fin n → ℝ × X) (hw : HeatChaosKernel.chronological (fun i ↦ (w i).1) T) :
    pathProduct p T x y w ≤
      (C*B)^(n+1)*Real.exp (-(c/2*(dist x y^dw/T)^q))*
        pathProduct (fun t ↦ p (σ*t)) T x y w := by
  let E := endpoints T x y w
  let a : ℕ → ℝ × X := fun i ↦ if hi : i < n+2 then E ⟨i,hi⟩ else (0,y)
  let l : ℕ → ℝ := fun i ↦ (a (i+1)).1 - (a i).1
  let z : ℕ → X := fun i ↦ (a i).2
  have ha (i : Fin (n+2)) : a i.val = E i := by
    simp only [a,dite_eq_left i.isLt,Fin.eta]
  have ha0 : a 0 = (0,y) := by
    calc
      _ = E 0 := ha 0
      _ = _ := by simp [E,endpoints]
  have haN : a (n+1) = (T,x) := by
    calc
      _ = E (Fin.last (n+1)) := ha _
      _ = _ := by simp [E,endpoints]
  have hmono := endpoint_times_strict T hT x y w hw
  have hlpos (i : ℕ) (hi : i < n+1) : 0 < l i := by
    let j : Fin (n+1) := ⟨i,hi⟩
    change 0 < (a j.succ.val).1-(a j.castSucc.val).1
    rw [ha,ha]
    exact sub_pos.mpr (hmono Fin.castSucc_lt_succ)
  have hsum : ∑ i ∈ range (n+1), l i = T := by
    calc
      _ = (a (n+1)).1-(a 0).1 := Finset.sum_range_sub (fun i ↦ (a i).1) (n+1)
      _ = T := by rw [haN,ha0]; exact sub_zero T
  have getProduct (P : ℝ → X → X → ℝ) :
      pathProduct P T x y w = ∏ i ∈ range (n+1), P (l i) (z (i+1)) (z i) := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro i _
    change P ((E i.succ).1-(E i.castSucc).1) (E i.succ).2 (E i.castSucc).2 =
      P ((a i.succ.val).1-(a i.castSucc.val).1) (a i.succ.val).2 (a i.castSucc.val).2
    rw [ha,ha]
  have H := HeatChainComparison.product_le p r dw c C hdw hc hC hl hu z (n+1) l hlpos
    (hsum.symm ▸ hT)
  have hs₀ : z 0 = y := congrArg Prod.snd ha0
  have hs₁ : z (n+1) = x := congrArg Prod.snd haN
  simp only [hsum,hs₀,hs₁,dist_comm y x] at H
  rw [getProduct,getProduct]
  have hsym' (t : ℝ) (i : ℕ) : p t (z (i+1)) (z i) = p t (z i) (z (i+1)) :=
    hsym t _ _
  simp_rw [hsym']
  exact H

end BCCK.FundamentalPathComparison
