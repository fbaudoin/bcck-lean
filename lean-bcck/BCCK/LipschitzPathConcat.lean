module
public import Mathlib.Topology.Path
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # A quantitative bound for literal half-interval path concatenation -/

@[expose] public section
open Set
open scoped NNReal
noncomputable section
namespace BCCK.LipschitzPathConcat
variable {M : Type*} [MetricSpace M] {x y z : M}

/-- Concatenating two K-Lipschitz paths gives an actual 2K-Lipschitz path. -/
theorem trans (K : ℝ≥0) (f : Path x y) (g : Path y z)
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) :
    LipschitzWith (2*K) (f.trans g) := by
  have hord (s t : unitInterval) (hst : s ≤ t) :
      dist ((f.trans g) s) ((f.trans g) t) ≤ 2*(K:ℝ)*((t:ℝ)-(s:ℝ)) := by
    have hst' : (s:ℝ) ≤ (t:ℝ) := hst
    rw [Path.trans_apply,Path.trans_apply]
    by_cases hs : (s:ℝ) ≤ 1/2
    · by_cases ht : (t:ℝ) ≤ 1/2
      · rw [dite_eq_left hs,dite_eq_left ht]
        let u : unitInterval := ⟨2*(s:ℝ),by constructor <;> linarith [s.property.1]⟩
        let v : unitInterval := ⟨2*(t:ℝ),by constructor <;> linarith [t.property.1]⟩
        change dist (f u) (f v) ≤ _
        have he : dist u v = 2*((t:ℝ)-(s:ℝ)) := by
          change |2*(s:ℝ)-2*(t:ℝ)| = _
          rw [abs_of_nonpos (by linarith)]
          ring
        calc
          _ ≤ (K:ℝ)*dist u v := hf.dist_le_mul u v
          _ = _ := by rw [he]; ring
      · rw [dite_eq_left hs,dite_eq_right ht]
        let u : unitInterval := ⟨2*(s:ℝ),by constructor <;> linarith [s.property.1]⟩
        let v : unitInterval := ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩
        change dist (f u) (g v) ≤ _
        have hu : dist u (1:unitInterval) = 1-2*(s:ℝ) := by
          change |2*(s:ℝ)-1| = _
          rw [abs_of_nonpos (by linarith)]
          ring
        have hv : dist (0:unitInterval) v = 2*(t:ℝ)-1 := by
          change |0-(2*(t:ℝ)-1)| = _
          rw [abs_of_nonpos (by linarith)]
          ring
        have h₁ := hf.dist_le_mul u 1
        have h₂ := hg.dist_le_mul 0 v
        rw [f.target,hu] at h₁
        rw [g.source,hv] at h₂
        calc
          _ ≤ dist (f u) y + dist y (g v) := dist_triangle _ _ _
          _ ≤ (K:ℝ)*(1-2*(s:ℝ))+(K:ℝ)*(2*(t:ℝ)-1) := add_le_add h₁ h₂
          _ = _ := by ring
    · have ht : ¬ (t:ℝ) ≤ 1/2 := by linarith
      rw [dite_eq_right hs,dite_eq_right ht]
      let u : unitInterval := ⟨2*(s:ℝ)-1,by constructor <;> linarith [s.property.2]⟩
      let v : unitInterval := ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩
      change dist (g u) (g v) ≤ _
      have he : dist u v = 2*((t:ℝ)-(s:ℝ)) := by
        change |(2*(s:ℝ)-1)-(2*(t:ℝ)-1)| = _
        rw [abs_of_nonpos (by linarith)]
        ring
      calc
        _ ≤ (K:ℝ)*dist u v := hg.dist_le_mul u v
        _ = _ := by rw [he]; ring
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total s t with hst | hts
  · have h := hord s t hst
    have he : dist s t = (t:ℝ)-(s:ℝ) := by
      change |(s:ℝ)-(t:ℝ)| = _
      rw [abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ) ≤ (t:ℝ) from hst))]
      ring
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat,he] using h
  · rw [dist_comm,dist_comm s t]
    have h := hord t s hts
    have he : dist t s = (s:ℝ)-(t:ℝ) := by
      change |(t:ℝ)-(s:ℝ)| = _
      rw [abs_of_nonpos (sub_nonpos.mpr (show (t:ℝ) ≤ (s:ℝ) from hts))]
      ring
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat,he] using h
end BCCK.LipschitzPathConcat
