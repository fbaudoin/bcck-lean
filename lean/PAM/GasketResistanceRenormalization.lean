module

public import PAM.GasketHarmonicExtension

/-! # Variational trace energy on the actual gasket stages

Finite-stage energies use the actual cell edges and the original half ordered-pair
normalization. Finite trace energies are distinct from effective resistance in the
full infinite graph; no global resistance or heat-kernel bound is asserted here.
-/

@[expose] public section
open scoped Classical BigOperators
noncomputable section
namespace PAM.GasketResistanceRenormalization
open GasketFiniteCells GasketHarmonicExtension

/-- The prescribed values at the three actual extreme vertices. -/
def Boundary (n : ℕ) (a b c : ℝ) (f : Point → ℝ) : Prop :=
  f 0 = a ∧ f ((2 ^ n : ℤ) • e₁) = b ∧ f ((2 ^ n : ℤ) • e₂) = c

/-- Explicit data on the actual six-vertex graph, extended by zero outside that graph. -/
def sixFunction (a b c u v w : ℝ) (x : Point) : ℝ :=
  if x = 0 then a else if x = 2 • e₁ then b else if x = 2 • e₂ then c else
    if x = e₁ then u else if x = e₂ then v else if x = e₁ + e₂ then w else 0

theorem sixFunction_boundary (a b c u v w : ℝ) :
    Boundary 1 a b c (sixFunction a b c u v w) := by
  norm_num [Boundary, sixFunction, e₁, e₂, Prod.ext_iff]

theorem sixFunction_energy (a b c u v w : ℝ) :
    orderedEnergy 1 (sixFunction a b c u v w) = sixEnergy a b c u v w := by
  rw [orderedEnergy_one]
  norm_num [sixFunction, e₁, e₂, Prod.ext_iff]

/-- The genuine minimizing function on the actual first finite stage. -/
def harmonicOne (a b c : ℝ) : Point → ℝ :=
  sixFunction a b c (midpoint₁ a b c) (midpoint₂ a b c) (midpoint₃ a b c)

theorem harmonicOne_boundary (a b c : ℝ) : Boundary 1 a b c (harmonicOne a b c) :=
  sixFunction_boundary _ _ _ _ _ _

theorem harmonicOne_energy (a b c : ℝ) :
    orderedEnergy 1 (harmonicOne a b c) = (3 / 5 : ℝ) * boundaryEnergy a b c := by
  rw [harmonicOne, sixFunction_energy, minimizer_energy]

/-- Every actual first-stage extension satisfies the exact trace lower bound. -/
theorem first_stage_lower (a b c : ℝ) (f : Point → ℝ) (hf : Boundary 1 a b c f) :
    (3 / 5 : ℝ) * boundaryEnergy a b c ≤ orderedEnergy 1 f := by
  rw [orderedEnergy_one]
  rcases hf with ⟨h₀, h₁, h₂⟩
  norm_num [e₁, e₂] at h₁ h₂ ⊢
  rw [h₀, h₁, h₂]
  exact minimum _ _ _ _ _ _

/-- The variational trace energy over genuine functions on the actual finite stage. -/
def traceEnergy (n : ℕ) (a b c : ℝ) : ℝ :=
  sInf {E | ∃ f : Point → ℝ, Boundary n a b c f ∧ orderedEnergy n f = E}

/-- The actual first-stage trace minimum is attained and has conductance factor 3/5. -/
theorem traceEnergy_one (a b c : ℝ) :
    traceEnergy 1 a b c = (3 / 5 : ℝ) * boundaryEnergy a b c := by
  let S : Set ℝ := {E | ∃ f : Point → ℝ, Boundary 1 a b c f ∧ orderedEnergy 1 f = E}
  have hm : (3 / 5 : ℝ) * boundaryEnergy a b c ∈ S :=
    ⟨harmonicOne a b c, harmonicOne_boundary a b c, harmonicOne_energy a b c⟩
  have hl : ∀ E ∈ S, (3 / 5 : ℝ) * boundaryEnergy a b c ≤ E := by
    rintro E ⟨f, hf, rfl⟩
    exact first_stage_lower a b c f hf
  exact le_antisymm (csInf_le ⟨_, hl⟩ hm) (le_csInf ⟨_, hm⟩ hl)

/-- The actual normalized finite-graph Dirichlet energy realizes the same variational value. -/
theorem finiteGraph_harmonicOne_energy (a b c : ℝ) :
    (finiteGraph 1).dirichletEnergy (fun x ↦ (harmonicOne a b c x.val : ℂ)) =
      (3 / 5 : ℝ) * boundaryEnergy a b c := by
  rw [finiteGraph_energy, harmonicOne_energy]


/-- Exact decomposition of actual stage energy into the three child-copy energies. -/
theorem energy_succ (n : ℕ) (f : Point → ℝ) :
    cellEnergy (n + 1) f = cellEnergy n f +
      cellEnergy n (fun x ↦ f (GasketStageGeometry.shift₁ n + x)) +
        cellEnergy n (fun x ↦ f (GasketStageGeometry.shift₂ n + x)) := by
  let A := (cells n).image (fun a ↦ GasketStageGeometry.shift₁ n + a)
  let B := (cells n).image (fun a ↦ GasketStageGeometry.shift₂ n + a)
  have h₀A : Disjoint (cells n) A := by
    apply Finset.disjoint_left.mpr
    intro a ha hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hA
    have ha' := cell_bounds n ha
    have hb' := cell_bounds n hb
    simp only [GasketStageGeometry.shift₁, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] at ha'
    simp [e₁] at ha'
    omega
  have h₀B : Disjoint (cells n) B := by
    apply Finset.disjoint_left.mpr
    intro a ha hB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    have ha' := cell_bounds n ha
    have hb' := cell_bounds n hb
    simp only [GasketStageGeometry.shift₂, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] at ha'
    simp [e₂] at ha'
    omega
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a hA hB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hB
    have hb' := cell_bounds n hb
    have hc' := cell_bounds n hc
    have he' := congrArg Prod.fst he
    simp only [GasketStageGeometry.shift₁, GasketStageGeometry.shift₂, Prod.fst_add,
      Prod.smul_fst] at he'
    simp [e₁, e₂] at he'
    omega
  unfold cellEnergy
  change (∑ a ∈ (cells n ∪ A) ∪ B, _) = _
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h₀B, hAB⟩),
    Finset.sum_union h₀A]
  dsimp only [A, B]
  rw [Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he),
    Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he)]
  simp only [add_assoc]

/-- Every actual extension on stage n satisfies the iterated trace-energy lower bound. -/
theorem stage_lower (n : ℕ) (f : Point → ℝ) :
    (3 / 5 : ℝ) ^ n * boundaryEnergy (f 0)
      (f ((2 ^ n : ℤ) • e₁)) (f ((2 ^ n : ℤ) • e₂)) ≤ cellEnergy n f := by
  induction n generalizing f with
  | zero => simp [cellEnergy, cells]
  | succ n ih =>
    let s₁ := GasketStageGeometry.shift₁ n
    let s₂ := GasketStageGeometry.shift₂ n
    have h₀ := ih f
    have h₁ := ih (fun x ↦ f (s₁ + x))
    have h₂ := ih (fun x ↦ f (s₂ + x))
    have hp := mul_le_mul_of_nonneg_left
      (minimum (f 0) (f (s₁ + s₁)) (f (s₂ + s₂)) (f s₁) (f s₂) (f (s₁ + s₂)))
      (show (0 : ℝ) ≤ (3 / 5 : ℝ) ^ n by positivity)
    have hs₁ : (2 ^ (n + 1) : ℤ) • e₁ = s₁ + s₁ := by
      dsimp [s₁, GasketStageGeometry.shift₁]
      rw [pow_succ, mul_comm, mul_smul]
      simp [two_smul]
    have hs₂ : (2 ^ (n + 1) : ℤ) • e₂ = s₂ + s₂ := by
      dsimp [s₂, GasketStageGeometry.shift₂]
      rw [pow_succ, mul_comm, mul_smul]
      simp [two_smul]
    rw [energy_succ, pow_succ, hs₁, hs₂]
    change _ ≤ cellEnergy n f + cellEnergy n (fun x ↦ f (s₁ + x)) +
      cellEnergy n (fun x ↦ f (s₂ + x))
    change (3 / 5 : ℝ) ^ n * boundaryEnergy (f 0) (f s₁) (f s₂) ≤ _ at h₀
    change (3 / 5 : ℝ) ^ n * boundaryEnergy (f (s₁ + 0))
      (f (s₁ + s₁)) (f (s₁ + s₂)) ≤ _ at h₁
    change (3 / 5 : ℝ) ^ n * boundaryEnergy (f (s₂ + 0))
      (f (s₂ + s₁)) (f (s₂ + s₂)) ≤ _ at h₂
    simp only [add_zero, add_comm s₂ s₁] at h₁ h₂
    unfold sixEnergy at hp
    nlinarith


open GasketStageGeometry

/-- Pasting on the three actual child copies; shared corners are handled by compatibility. -/
def paste (n : ℕ) (f₀ f₁ f₂ : Point → ℝ) (x : Point) : ℝ :=
  if x ∈ vertices n then f₀ x else
    if x ∈ copy n (shift₁ n) then f₁ (x - shift₁ n) else f₂ (x - shift₂ n)

theorem paste_base (n : ℕ) (f₀ f₁ f₂ : Point → ℝ) (x : Point) (hx : x ∈ vertices n) :
    paste n f₀ f₁ f₂ x = f₀ x := by simp [paste, hx]

theorem paste_first (n : ℕ) (f₀ f₁ f₂ : Point → ℝ)
    (hcompat : f₀ (shift₁ n) = f₁ 0) (x : Point) (hx : x ∈ vertices n) :
    paste n f₀ f₁ f₂ (shift₁ n + x) = f₁ x := by
  have hc : shift₁ n + x ∈ copy n (shift₁ n) := (mem_copy n _ _).mpr ⟨x, hx, rfl⟩
  by_cases hb : shift₁ n + x ∈ vertices n
  · have he : shift₁ n + x = shift₁ n := by
      have hi : shift₁ n + x ∈ vertices n ∩ copy n (shift₁ n) := Finset.mem_inter.mpr ⟨hb, hc⟩
      simpa only [inter_first, Finset.mem_singleton] using hi
    have hx0 : x = 0 := add_left_cancel (he.trans (add_zero _).symm)
    subst x
    simpa only [add_zero, shift₁] using
      (paste_base n f₀ f₁ f₂ _ (extreme_vertices n).1).trans hcompat
  · simp [paste, hb, hc]

theorem paste_second (n : ℕ) (f₀ f₁ f₂ : Point → ℝ)
    (hcompat₀ : f₀ (shift₂ n) = f₂ 0) (hcompat₁ : f₁ (shift₂ n) = f₂ (shift₁ n))
    (x : Point) (hx : x ∈ vertices n) :
    paste n f₀ f₁ f₂ (shift₂ n + x) = f₂ x := by
  have hc : shift₂ n + x ∈ copy n (shift₂ n) := (mem_copy n _ _).mpr ⟨x, hx, rfl⟩
  by_cases hb : shift₂ n + x ∈ vertices n
  · have he : shift₂ n + x = shift₂ n := by
      have hi : shift₂ n + x ∈ vertices n ∩ copy n (shift₂ n) := Finset.mem_inter.mpr ⟨hb, hc⟩
      simpa only [inter_second, Finset.mem_singleton] using hi
    have hx0 : x = 0 := add_left_cancel (he.trans (add_zero _).symm)
    subst x
    simpa only [add_zero, shift₂] using
      (paste_base n f₀ f₁ f₂ _ (extreme_vertices n).2).trans hcompat₀
  · by_cases h₁ : shift₂ n + x ∈ copy n (shift₁ n)
    · have he : shift₂ n + x = shift₁ n + shift₂ n := by
        have hi : shift₂ n + x ∈ copy n (shift₁ n) ∩ copy n (shift₂ n) :=
          Finset.mem_inter.mpr ⟨h₁, hc⟩
        simpa only [inter_translated, Finset.mem_singleton] using hi
      have hx₁ : x = shift₁ n := add_left_cancel (he.trans (add_comm _ _))
      have hv : paste n f₀ f₁ f₂ (shift₂ n + x) = f₁ (shift₂ n + x - shift₁ n) := by
        simp only [paste, ite_eq_right hb, ite_eq_left h₁]
      rw [hv, hx₁, add_sub_cancel_right]
      exact hcompat₁
    · simp [paste, hb, h₁]

theorem cellEnergy_congr (n : ℕ) (f g : Point → ℝ)
    (hfg : ∀ x ∈ vertices n, f x = g x) : cellEnergy n f = cellEnergy n g := by
  apply Finset.sum_congr rfl
  intro a ha
  have h₀ := hfg a ((mem_vertices n a).mpr ⟨a, ha, 0, by simp [corners], add_zero _⟩)
  have h₁ := hfg (a + e₁) ((mem_vertices n _).mpr ⟨a, ha, e₁, by simp [corners], rfl⟩)
  have h₂ := hfg (a + e₂) ((mem_vertices n _).mpr ⟨a, ha, e₂, by simp [corners], rfl⟩)
  rw [h₀, h₁, h₂]

/-- Compatible genuine child functions paste without adding or losing any unit-edge energy. -/
theorem paste_energy (n : ℕ) (f₀ f₁ f₂ : Point → ℝ)
    (hc₁ : f₀ (shift₁ n) = f₁ 0) (hc₂ : f₀ (shift₂ n) = f₂ 0)
    (hc₃ : f₁ (shift₂ n) = f₂ (shift₁ n)) :
    cellEnergy (n + 1) (paste n f₀ f₁ f₂) =
      cellEnergy n f₀ + cellEnergy n f₁ + cellEnergy n f₂ := by
  rw [energy_succ, cellEnergy_congr n _ f₀ (paste_base n f₀ f₁ f₂),
    cellEnergy_congr n _ f₁ (paste_first n f₀ f₁ f₂ hc₁),
    cellEnergy_congr n _ f₂ (paste_second n f₀ f₁ f₂ hc₂ hc₃)]


theorem double_scale (n : ℕ) (c : Point) :
    (2 ^ (n + 1) : ℤ) • c = (2 ^ n : ℤ) • c + (2 ^ n : ℤ) • c := by
  rw [pow_succ, mul_comm, mul_smul]
  simp [two_smul]

/-- Compatible child boundary values give the prescribed actual outer boundary. -/
theorem paste_boundary (n : ℕ) (a b c u v w : ℝ) (f₀ f₁ f₂ : Point → ℝ)
    (h₀ : Boundary n a u v f₀) (h₁ : Boundary n u b w f₁)
    (h₂ : Boundary n v w c f₂) : Boundary (n + 1) a b c (paste n f₀ f₁ f₂) := by
  have hc₁ : f₀ (shift₁ n) = f₁ 0 := h₀.2.1.trans h₁.1.symm
  have hc₂ : f₀ (shift₂ n) = f₂ 0 := h₀.2.2.trans h₂.1.symm
  have hc₃ : f₁ (shift₂ n) = f₂ (shift₁ n) := h₁.2.2.trans h₂.2.1.symm
  refine ⟨?_, ?_, ?_⟩
  · exact (paste_base n f₀ f₁ f₂ 0 (zero_mem_vertices n)).trans h₀.1
  · rw [double_scale]
    change paste n f₀ f₁ f₂ (shift₁ n + shift₁ n) = b
    exact (paste_first n f₀ f₁ f₂ hc₁ _ (extreme_vertices n).1).trans h₁.2.1
  · rw [double_scale]
    change paste n f₀ f₁ f₂ (shift₂ n + shift₂ n) = c
    exact (paste_second n f₀ f₁ f₂ hc₂ hc₃ _ (extreme_vertices n).2).trans h₂.2.2

/-- Actual minimizing extensions exist at every finite stage, with exact iterated energy. -/
theorem exists_minimizer (n : ℕ) (a b c : ℝ) :
    ∃ f : Point → ℝ, Boundary n a b c f ∧
      cellEnergy n f = (3 / 5 : ℝ) ^ n * boundaryEnergy a b c := by
  induction n generalizing a b c with
  | zero =>
    let f := sixFunction a 0 0 b c 0
    have hf : Boundary 0 a b c f := by
      norm_num [Boundary, f, sixFunction, e₁, e₂, Prod.ext_iff]
    refine ⟨f, hf, ?_⟩
    norm_num [cellEnergy, cells, f, sixFunction, e₁, e₂, Prod.ext_iff]
  | succ n ih =>
    let u := midpoint₁ a b c
    let v := midpoint₂ a b c
    let w := midpoint₃ a b c
    obtain ⟨f₀, h₀, he₀⟩ := ih a u v
    obtain ⟨f₁, h₁, he₁⟩ := ih u b w
    obtain ⟨f₂, h₂, he₂⟩ := ih v w c
    refine ⟨paste n f₀ f₁ f₂, paste_boundary n a b c u v w f₀ f₁ f₂ h₀ h₁ h₂, ?_⟩
    have hc₁ : f₀ (shift₁ n) = f₁ 0 := h₀.2.1.trans h₁.1.symm
    have hc₂ : f₀ (shift₂ n) = f₂ 0 := h₀.2.2.trans h₂.1.symm
    have hc₃ : f₁ (shift₂ n) = f₂ (shift₁ n) := h₁.2.2.trans h₂.2.1.symm
    rw [paste_energy n f₀ f₁ f₂ hc₁ hc₂ hc₃, he₀, he₁, he₂]
    calc
      _ = (3 / 5 : ℝ) ^ n * sixEnergy a b c u v w := by unfold sixEnergy; ring
      _ = (3 / 5 : ℝ) ^ n * ((3 / 5 : ℝ) * boundaryEnergy a b c) := by
        rw [minimizer_energy]
      _ = (3 / 5 : ℝ) ^ (n + 1) * boundaryEnergy a b c := by rw [pow_succ]; ring

/-- The iterated lower bound is for every genuine competitor with the exact outer boundary. -/
theorem all_stage_lower (n : ℕ) (a b c : ℝ) (f : Point → ℝ) (hf : Boundary n a b c f) :
    (3 / 5 : ℝ) ^ n * boundaryEnergy a b c ≤ orderedEnergy n f := by
  rw [orderedEnergy_eq_cellEnergy]
  simpa only [hf.1, hf.2.1, hf.2.2] using stage_lower n f

/-- Exact variational trace renormalization on every actual finite gasket stage. -/
theorem traceEnergy_eq (n : ℕ) (a b c : ℝ) :
    traceEnergy n a b c = (3 / 5 : ℝ) ^ n * boundaryEnergy a b c := by
  obtain ⟨f, hf, he⟩ := exists_minimizer n a b c
  let S : Set ℝ := {E | ∃ g : Point → ℝ, Boundary n a b c g ∧ orderedEnergy n g = E}
  have hm : (3 / 5 : ℝ) ^ n * boundaryEnergy a b c ∈ S :=
    ⟨f, hf, (orderedEnergy_eq_cellEnergy n f).trans he⟩
  have hl : ∀ E ∈ S, (3 / 5 : ℝ) ^ n * boundaryEnergy a b c ≤ E := by
    rintro E ⟨g, hg, rfl⟩
    exact all_stage_lower n a b c g hg
  exact le_antisymm (csInf_le ⟨_, hl⟩ hm) (le_csInf ⟨_, hm⟩ hl)

/-- The cited boundary values (1,0,0) have exactly the original factor 2(3/5)^n. -/
theorem traceEnergy_unit (n : ℕ) : traceEnergy n 1 0 0 = 2 * (3 / 5 : ℝ) ^ n := by
  rw [traceEnergy_eq]
  norm_num [boundaryEnergy]
  ring


/-- Actual unnormalized harmonic balance on a finite original unit-edge stage. -/
def balance (n : ℕ) (f : Point → ℝ) (x : Point) : ℝ :=
  ∑ y ∈ vertices n, if Edge n x y then f y - f x else 0

/-- The explicit first-stage minimizer is harmonic at each actual interior vertex. -/
theorem harmonicOne_balance (a b c : ℝ) :
    balance 1 (harmonicOne a b c) e₁ = 0 ∧
    balance 1 (harmonicOne a b c) e₂ = 0 ∧
    balance 1 (harmonicOne a b c) (e₁ + e₂) = 0 := by
  norm_num [balance, harmonicOne, sixFunction, Finset.sum_insert, or_and_right,
    exists_or, vertices, cells, corners, Edge, e₁, e₂, Prod.ext_iff,
    show (0 : Point) = ((0 : ℤ), (0 : ℤ)) from rfl, midpoint₁, midpoint₂, midpoint₃]
  constructor <;> [ring; constructor <;> ring]

/-- The minimizing functions attain the exact trace value in the existing complex graph energy. -/
theorem exists_finiteGraph_minimizer (n : ℕ) (a b c : ℝ) :
    ∃ f : Point → ℝ, Boundary n a b c f ∧
      (finiteGraph n).dirichletEnergy (fun x ↦ (f x.val : ℂ)) =
        (3 / 5 : ℝ) ^ n * boundaryEnergy a b c := by
  obtain ⟨f, hf, he⟩ := exists_minimizer n a b c
  exact ⟨f, hf, (finiteGraph_energy n f).trans ((orderedEnergy_eq_cellEnergy n f).trans he)⟩

end PAM.GasketResistanceRenormalization
