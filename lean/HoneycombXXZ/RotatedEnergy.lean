-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.EnergyLimit

/-!
# The bulk energy density is invariant under the rotation by 120 degrees
-/

@[expose] public section

open scoped Matrix
open Filter Topology

noncomputable section

namespace HoneycombXXZ

/-- Lattice symmetries: a bijection `γ` of the sites that maps bonds to bonds and complete cells to
sets of bounded distortion keeps the bulk energy density. We need it for the rotation
`A(i, j) ↦ A(-i-j, i)`, `B(i, j) ↦ B(-i-j-1, i)` by 120 degrees, which permutes the three bond
directions cyclically. -/
def rotateSite (u : Site) : Site :=
  if u.2 then ((-u.1.1 - u.1.2 - 1, u.1.1), true) else ((-u.1.1 - u.1.2, u.1.1), false)

private def rotateCell (c : Cell) : Cell := (-c.1 - c.2, c.1)

private def rotateCellEquiv : Cell ≃ Cell where
  toFun := rotateCell
  invFun c := (c.2, -c.1 - c.2)
  left_inv c := by
    rcases c with ⟨i, j⟩
    refine Prod.ext ?_ ?_ <;> dsimp [rotateCell] <;> ring
  right_inv c := by
    rcases c with ⟨i, j⟩
    refine Prod.ext ?_ ?_ <;> dsimp [rotateCell] <;> ring

private lemma rotateCell_add (c d : Cell) :
    rotateCell (c + d) = rotateCell c + rotateCell d := by
  rcases c with ⟨c1, c2⟩
  rcases d with ⟨d1, d2⟩
  refine Prod.ext ?_ ?_ <;> simp [rotateCell] <;> ring

private lemma rotateSite_snd (u : Site) : (rotateSite u).2 = u.2 := by
  rcases u with ⟨c, _ | _⟩ <;> rfl

private lemma rotateSite_true_fst (c : Cell) :
    (rotateSite (c, true)).1 = rotateCell c - (1, 0) := by
  rcases c with ⟨i, j⟩
  refine Prod.ext ?_ ?_ <;> simp [rotateSite, rotateCell]

private def rotateSiteEquiv : Site ≃ Site where
  toFun := rotateSite
  invFun u :=
    if u.2 then ((u.1.2, -u.1.1 - u.1.2 - 1), true) else ((u.1.2, -u.1.1 - u.1.2), false)
  left_inv u := by
    rcases u with ⟨⟨i, j⟩, _ | _⟩ <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
      simp [rotateSite] <;> ring
  right_inv u := by
    rcases u with ⟨⟨i, j⟩, _ | _⟩ <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
      simp [rotateSite] <;> ring

private lemma rotateSite_add_zsmul (c d : Cell) (k : ℤ) (s : Bool) :
    rotateSite (c + k • d, s) =
      ((rotateSite (c, s)).1 + k • rotateCell d, (rotateSite (c, s)).2) := by
  rcases c with ⟨c1, c2⟩
  rcases d with ⟨d1, d2⟩
  cases s <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp [rotateSite, rotateCell, smul_eq_mul, zsmul_eq_mul] <;> ring

private def rotDir : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv α := by fin_cases α <;> rfl
  right_inv α := by fin_cases α <;> rfl

private lemma rotateCell_step (c : Cell) (α : Fin 3) :
    rotateCell (c + step α) - (1, 0) = rotateCell c + step (rotDir α) := by
  rcases c with ⟨i, j⟩
  fin_cases α
  · change rotateCell ((i, j) + (0, 0)) - (1, 0) = rotateCell (i, j) + (-1, 0)
    refine Prod.ext ?_ ?_ <;> simp [rotateCell] <;> ring
  · change rotateCell ((i, j) + (-1, 0)) - (1, 0) = rotateCell (i, j) + (0, -1)
    refine Prod.ext ?_ ?_ <;> simp [rotateCell] <;> ring
  · change rotateCell ((i, j) + (0, -1)) - (1, 0) = rotateCell (i, j) + (0, 0)
    refine Prod.ext ?_ ?_ <;> simp [rotateCell] <;> ring

private lemma rotateCell_add_step (c : Cell) (α : Fin 3) :
    rotateCell (c + step α) = rotateCell c + step (rotDir α) + (1, 0) := by
  rw [← rotateCell_step c α]
  abel

private lemma embed_sum {W V ι : Type*} (f : W → V) (s : Finset ι) (A : ι → Op W) :
    embed f (∑ i ∈ s, A i) = ∑ i ∈ s, embed f (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embed_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embed_add, ih]

private lemma embed_sub {W V : Type*} (f : W → V) (A B : Op W) :
    embed f (A - B) = embed f A - embed f B := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ B, ← neg_one_smul ℂ (embed f B),
    embed_add, embed_smul]

private lemma embed_staggered {G₁ G₂ : Type*} {f : SiteOf G₁ → SiteOf G₂}
    (hf : Function.Injective f) (hsnd : ∀ u, (f u).2 = u.2) (a : Comp) (u : SiteOf G₁) :
    embed f (staggered a u) = staggered a (f u) := by
  simp only [staggered, embed_smul, embed_spin hf, hsnd]

private lemma embed_bondTerm {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f) (Δ : ℝ) (u v : W) :
    embed f (bondTerm Δ u v) = bondTerm Δ (f u) (f v) := by
  simp only [bondTerm, embed_add, embed_smul, embed_mul hf, embed_spin hf]

private lemma embed_fieldBondTerm {G₁ G₂ : Type*} [Fintype G₁] [DecidableEq G₁]
    [Fintype G₂] [DecidableEq G₂] {f : SiteOf G₁ → SiteOf G₂} (hf : Function.Injective f)
    (hsnd : ∀ u, (f u).2 = u.2) (Δ : ℝ) (a : Comp) (h₂ : SiteOf G₂ → ℝ) (u v : SiteOf G₁) :
    embed f (fieldBondTerm Δ a (h₂ ∘ f) u v) = fieldBondTerm Δ a h₂ (f u) (f v) := by
  simp only [fieldBondTerm, Function.comp_apply, embed_add, embed_sub, embed_smul,
    embed_one, embed_bondTerm hf, embed_staggered hf hsnd]

private lemma energy_zero {n : Type*} [Fintype n] (v : n → ℂ) :
    energy (0 : Matrix n n ℂ) v = 0 := by
  simp [energy]

private lemma energy_neg {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    energy (-M) v = -energy M v := by
  simp [energy, Matrix.neg_mulVec, dotProduct_neg]

private lemma energy_add {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (v : n → ℂ) :
    energy (M + N) v = energy M v + energy N v := by
  simp [energy, Matrix.add_mulVec, dotProduct_add]

private lemma energy_sub {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (v : n → ℂ) :
    energy (M - N) v = energy M v - energy N v := by
  rw [sub_eq_add_neg, energy_add, energy_neg, sub_eq_add_neg]

private lemma energy_sum {n ι : Type*} [Fintype n] (s : Finset ι) (f : ι → Matrix n n ℂ)
    (v : n → ℂ) : energy (∑ i ∈ s, f i) v = ∑ i ∈ s, energy (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, energy_add, ih]

private lemma bondBound_nonneg (Δ : ℝ) (a : Comp) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ bondBound Δ a M := by
  unfold bondBound
  positivity

private lemma sum_sub_sum_eq_sdiff {α G : Type*} [DecidableEq α] [AddCommGroup G]
    (s t : Finset α) (f : α → G) :
    (∑ x ∈ s, f x) - (∑ x ∈ t, f x) = (∑ x ∈ s \ t, f x) - (∑ x ∈ t \ s, f x) := by
  have hs_disj : Disjoint (s \ t) (s ∩ t) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have ht_disj : Disjoint (t \ s) (s ∩ t) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
  have hs_union : s \ t ∪ s ∩ t = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have ht_union : t \ s ∪ s ∩ t = t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hs : ∑ x ∈ s, f x = (∑ x ∈ s \ t, f x) + ∑ x ∈ s ∩ t, f x := by
    rw [← Finset.sum_union hs_disj, hs_union]
  have ht : ∑ x ∈ t, f x = (∑ x ∈ t \ s, f x) + ∑ x ∈ s ∩ t, f x := by
    rw [← Finset.sum_union ht_disj, ht_union]
  rw [hs, ht]
  abel

private lemma filter_map_rotateCell (C : Finset Cell) (e : Cell) :
    (C.map rotateCellEquiv.toEmbedding).filter
        (fun c' => c' + e ∉ C.map rotateCellEquiv.toEmbedding) =
      (C.filter (fun c => c + rotateCellEquiv.symm e ∉ C)).map rotateCellEquiv.toEmbedding := by
  ext c'
  simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hnot⟩
    refine ⟨c, ⟨hc, ?_⟩, rfl⟩
    intro hmem
    apply hnot
    refine ⟨c + rotateCellEquiv.symm e, hmem, ?_⟩
    calc rotateCellEquiv (c + rotateCellEquiv.symm e)
        = rotateCellEquiv c + rotateCellEquiv (rotateCellEquiv.symm e) :=
          rotateCell_add c (rotateCellEquiv.symm e)
      _ = rotateCellEquiv c + e := by rw [rotateCellEquiv.apply_symm_apply]
  · rintro ⟨c, ⟨hc, hnot⟩, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro ⟨c₁, hc₁, heq⟩
    apply hnot
    have h1 : rotateCellEquiv (c + rotateCellEquiv.symm e) = rotateCellEquiv c₁ := by
      calc rotateCellEquiv (c + rotateCellEquiv.symm e)
          = rotateCellEquiv c + rotateCellEquiv (rotateCellEquiv.symm e) :=
            rotateCell_add c (rotateCellEquiv.symm e)
        _ = rotateCellEquiv c + e := by rw [rotateCellEquiv.apply_symm_apply]
        _ = rotateCellEquiv c₁ := heq.symm
    have h2 : c + rotateCellEquiv.symm e = c₁ := rotateCellEquiv.injective h1
    rwa [h2]

private lemma card_boundaryCells_map_rotateCell_le (C : Finset Cell) :
    (boundaryCells (C.map rotateCellEquiv.toEmbedding)).card ≤ 6 * (boundaryCells C).card := by
  set C' := C.map rotateCellEquiv.toEmbedding
  have hsub : boundaryCells C' ⊆
      (((C'.filter fun c => c + (1, 0) ∉ C') ∪
        (C'.filter fun c => c + (-1, 0) ∉ C')) ∪
        (C'.filter fun c => c + (0, 1) ∉ C')) ∪
        (C'.filter fun c => c + (0, -1) ∉ C') := by
    intro c hc
    simp only [boundaryCells, Finset.mem_filter, Finset.mem_union] at hc ⊢
    rcases hc with ⟨hcC, h1 | h2 | h3 | h4⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hcC, h1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hcC, h2⟩))
    · exact Or.inl (Or.inr ⟨hcC, h3⟩)
    · exact Or.inr ⟨hcC, h4⟩
  have hcard : ∀ e : Cell, (C'.filter fun c => c + e ∉ C').card ≤
      ((rotateCellEquiv.symm e).1.natAbs + (rotateCellEquiv.symm e).2.natAbs) *
        (boundaryCells C).card := by
    intro e
    rw [filter_map_rotateCell, Finset.card_map]
    exact card_filter_add_notMem_le C (rotateCellEquiv.symm e)
  have h1 := hcard (1, 0)
  have h2 := hcard (-1, 0)
  have h3 := hcard (0, 1)
  have h4 := hcard (0, -1)
  have he1 : rotateCellEquiv.symm (1, 0) = (0, -1) := by simp [rotateCellEquiv]
  have he2 : rotateCellEquiv.symm (-1, 0) = (0, 1) := by simp [rotateCellEquiv]
  have he3 : rotateCellEquiv.symm (0, 1) = (1, -1) := by simp [rotateCellEquiv]
  have he4 : rotateCellEquiv.symm (0, -1) = (-1, 1) := by simp [rotateCellEquiv]
  rw [he1] at h1; rw [he2] at h2; rw [he3] at h3; rw [he4] at h4
  dsimp only at h1 h2 h3 h4
  simp only [Int.natAbs_zero, Int.natAbs_one, Int.natAbs_neg] at h1 h2 h3 h4
  have hu1 := Finset.card_union_le
    (((C'.filter fun c => c + (1, 0) ∉ C') ∪ (C'.filter fun c => c + (-1, 0) ∉ C')) ∪
      (C'.filter fun c => c + (0, 1) ∉ C'))
    (C'.filter fun c => c + (0, -1) ∉ C')
  have hu2 := Finset.card_union_le
    ((C'.filter fun c => c + (1, 0) ∉ C') ∪ (C'.filter fun c => c + (-1, 0) ∉ C'))
    (C'.filter fun c => c + (0, 1) ∉ C')
  have hu3 := Finset.card_union_le
    (C'.filter fun c => c + (1, 0) ∉ C')
    (C'.filter fun c => c + (-1, 0) ∉ C')
  have hle := Finset.card_le_card hsub
  omega

private lemma isFolner_map_rotateCell {C : ℕ → Finset Cell} (hC : IsFolner C) :
    IsFolner (fun n => (C n).map rotateCellEquiv.toEmbedding) := by
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hC.1 n
    exact ⟨rotateCellEquiv c, Finset.mem_map.mpr ⟨c, hc, rfl⟩⟩
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (by simpa [mul_zero] using hC.2.const_mul (6 : ℝ))
    rw [Finset.card_map]
    have hle : ((boundaryCells ((C n).map rotateCellEquiv.toEmbedding)).card : ℝ) ≤
        6 * ((boundaryCells (C n)).card : ℝ) := by
      exact_mod_cast card_boundaryCells_map_rotateCell_le (C n)
    calc ((boundaryCells ((C n).map rotateCellEquiv.toEmbedding)).card : ℝ) / ((C n).card : ℝ)
        ≤ (6 * ((boundaryCells (C n)).card : ℝ)) / ((C n).card : ℝ) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = 6 * (((boundaryCells (C n)).card : ℝ) / ((C n).card : ℝ)) := mul_div_assoc _ _ _

private lemma rotateSite_fst_mem_D (C : Finset Cell) (u : SiteOf C) :
    (rotateSite (u.1, u.2)).1 ∈
      C.map rotateCellEquiv.toEmbedding ∪
        (C.map rotateCellEquiv.toEmbedding).image (fun c => c - (1, 0)) := by
  have hmem : rotateCell u.1 ∈ C.map rotateCellEquiv.toEmbedding :=
    Finset.mem_map.mpr ⟨u.1, u.1.2, rfl⟩
  cases hs : u.2
  · apply Finset.mem_union_left
    simpa [rotateSite, rotateCell, hs] using hmem
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨rotateCell u.1, hmem, ?_⟩
    rw [rotateSite_true_fst]

private def termOnD (Δ : ℝ) (a : Comp) (h : Site → ℝ) (D : Finset Cell) (b : Cell × Fin 3) :
    Op (SiteOf D) :=
  if h1 : b.1 ∈ D then
    if h2 : b.1 + step b.2 ∈ D then
      fieldBondTerm Δ a (fun u : SiteOf D => h (u.1, u.2))
        (⟨b.1, h1⟩, false) (⟨b.1 + step b.2, h2⟩, true)
    else 0
  else 0

private lemma termOnD_of_mem {Δ : ℝ} {a : Comp} {h : Site → ℝ} {D : Finset Cell}
    {b : Cell × Fin 3} (h1 : b.1 ∈ D) (h2 : b.1 + step b.2 ∈ D) :
    termOnD Δ a h D b =
      fieldBondTerm Δ a (fun u : SiteOf D => h (u.1, u.2))
        (⟨b.1, h1⟩, false) (⟨b.1 + step b.2, h2⟩, true) := by
  simp [termOnD, h1, h2]

private lemma abs_energy_termOnD_le (Δ : ℝ) (a : Comp) {h : Site → ℝ} {M : ℝ}
    (hBM : BondBounded h M) (hM0 : 0 ≤ M) (D : Finset Cell) (b : Cell × Fin 3)
    (x : (SiteOf D → Bool) → ℂ) :
    |energy (termOnD Δ a h D b) x| ≤ bondBound Δ a M * normSq x := by
  unfold termOnD
  split_ifs with h1 h2
  · exact abs_energy_fieldBondTerm_le Δ a (fun u : SiteOf D => h (u.1, u.2))
      Bool.false_ne_true (hBM b.1 b.2) x
  · rw [energy_zero, abs_zero]
    exact mul_nonneg (bondBound_nonneg Δ a hM0) (normSq_nonneg x)
  · rw [energy_zero, abs_zero]
    exact mul_nonneg (bondBound_nonneg Δ a hM0) (normSq_nonneg x)

private def shiftBondEquiv : (Cell × Fin 3) ≃ (Cell × Fin 3) where
  toFun b := (b.1 + step b.2, b.2)
  invFun b := (b.1 - step b.2, b.2)
  left_inv b := by
    rcases b with ⟨⟨i, j⟩, α⟩
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp <;> ring
  right_inv b := by
    rcases b with ⟨⟨i, j⟩, α⟩
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp <;> ring

private lemma abs_openEnergy_rotate_sub_le (Δ : ℝ) (a : Comp) {h : Site → ℝ} {M : ℝ}
    (hBM : BondBounded h M) (hM0 : 0 ≤ M) (C : Finset Cell) :
    |groundEnergy (openHamiltonian Δ a C (h ∘ rotateSite)) -
      groundEnergy (openHamiltonian Δ a (C.map rotateCellEquiv.toEmbedding) h)| ≤
      6 * ((boundaryCells (C.map rotateCellEquiv.toEmbedding)).card : ℝ) * bondBound Δ a M := by
  set C' : Finset Cell := C.map rotateCellEquiv.toEmbedding
  set D : Finset Cell := C' ∪ C'.image (fun c => c - (1, 0))
  set S₁ : Finset (Cell × Fin 3) :=
    (C' ×ˢ (Finset.univ : Finset (Fin 3))).filter fun b => b.1 + step b.2 + (1, 0) ∈ C'
  set S₂ : Finset (Cell × Fin 3) :=
    (C' ×ˢ (Finset.univ : Finset (Fin 3))).filter fun b => b.1 + step b.2 ∈ C'
  let f₁ : SiteOf C → SiteOf D := fun u =>
    (⟨(rotateSite (u.1, u.2)).1, rotateSite_fst_mem_D C u⟩, u.2)
  let f₂ : SiteOf C' → SiteOf D := fun u =>
    (⟨u.1, Finset.mem_union_left _ u.1.2⟩, u.2)
  have hf₁_snd : ∀ u, (f₁ u).2 = u.2 := fun _ => rfl
  have hf₂_snd : ∀ u, (f₂ u).2 = u.2 := fun _ => rfl
  have hf₁_site : ∀ u : SiteOf C,
      (((f₁ u).1 : Cell), (f₁ u).2) = rotateSite ((u.1 : Cell), u.2) := by
    intro u
    refine Prod.ext rfl ?_
    exact (rotateSite_snd ((u.1 : Cell), u.2)).symm
  have hf₁ : Function.Injective f₁ := by
    intro u v huv
    have hsite : rotateSite ((u.1 : Cell), u.2) = rotateSite ((v.1 : Cell), v.2) := by
      rw [← hf₁_site u, ← hf₁_site v, huv]
    have heq := rotateSiteEquiv.injective hsite
    exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  have hf₂ : Function.Injective f₂ := by
    intro u v huv
    exact Prod.ext
      (Subtype.ext (congrArg (fun w : SiteOf D => (w.1 : Cell)) huv))
      (congrArg (fun w : SiteOf D => w.2) huv)
  have hh₁ : (fun u : SiteOf D => h (u.1, u.2)) ∘ f₁ =
      fun u : SiteOf C => (h ∘ rotateSite) (u.1, u.2) := by
    funext u
    simp only [Function.comp_apply, hf₁_site]
  have hH₁ : embed f₁ (openHamiltonian Δ a C (h ∘ rotateSite)) =
      ∑ b ∈ S₁, termOnD Δ a h D b := by
    unfold openHamiltonian
    rw [embed_sum]
    simp_rw [embed_sum]
    trans (∑ c : C, ∑ α : Fin 3,
      if rotateCell (c : Cell) + step (rotDir α) + (1, 0) ∈ C' then
        termOnD Δ a h D (rotateCell (c : Cell), rotDir α)
      else 0)
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => ?_
      have hiff : ((c : Cell) + step α ∈ C) ↔
          (rotateCell (c : Cell) + step (rotDir α) + (1, 0) ∈ C') := by
        rw [← rotateCell_add_step (c : Cell) α]
        constructor
        · intro hc
          exact Finset.mem_map.mpr ⟨(c : Cell) + step α, hc, rfl⟩
        · intro hc'
          rcases Finset.mem_map.mp hc' with ⟨x, hx, hxeq⟩
          have hx' : x = (c : Cell) + step α := rotateCellEquiv.injective hxeq
          rwa [← hx']
      by_cases hc : (c : Cell) + step α ∈ C
      · have hc' : rotateCell (c : Cell) + step (rotDir α) + (1, 0) ∈ C' := hiff.mp hc
        rw [dif_pos hc, if_pos hc', ← hh₁, embed_fieldBondTerm hf₁ hf₁_snd]
        have h1 : rotateCell (c : Cell) ∈ D :=
          Finset.mem_union_left _ (Finset.mem_map.mpr ⟨c.1, c.2, rfl⟩)
        have h2 : rotateCell (c : Cell) + step (rotDir α) ∈ D := by
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨_, hc', by abel⟩
        rw [termOnD_of_mem h1 h2]
        have hu : f₁ (c, false) = (⟨rotateCell (c : Cell), h1⟩, false) :=
          Prod.ext (Subtype.ext rfl) rfl
        have hv : f₁ (⟨(c : Cell) + step α, hc⟩, true) =
            (⟨rotateCell (c : Cell) + step (rotDir α), h2⟩, true) := by
          refine Prod.ext (Subtype.ext ?_) rfl
          change (rotateSite ((c : Cell) + step α, true)).1 =
            rotateCell (c : Cell) + step (rotDir α)
          rw [rotateSite_true_fst, rotateCell_step]
        rw [hu, hv]
      · have hc' : rotateCell (c : Cell) + step (rotDir α) + (1, 0) ∉ C' :=
          fun h' => hc (hiff.mpr h')
        rw [dif_neg hc, if_neg hc', embed_zero]
    · rw [Finset.sum_coe_sort C (fun c => ∑ α : Fin 3,
        if rotateCell c + step (rotDir α) + (1, 0) ∈ C' then
          termOnD Δ a h D (rotateCell c, rotDir α)
        else 0)]
      have hmap : (∑ c ∈ C, ∑ α : Fin 3,
          if rotateCell c + step (rotDir α) + (1, 0) ∈ C' then
            termOnD Δ a h D (rotateCell c, rotDir α)
          else 0) =
          ∑ c' ∈ C', ∑ β : Fin 3,
            if c' + step β + (1, 0) ∈ C' then termOnD Δ a h D (c', β) else 0 := by
        have hstep1 : (∑ c' ∈ C', ∑ β : Fin 3,
            if c' + step β + (1, 0) ∈ C' then termOnD Δ a h D (c', β) else 0) =
            ∑ c ∈ C, ∑ β : Fin 3,
              if rotateCell c + step β + (1, 0) ∈ C' then
                termOnD Δ a h D (rotateCell c, β)
              else 0 :=
          Finset.sum_map C rotateCellEquiv.toEmbedding
            (fun c' => ∑ β : Fin 3,
              if c' + step β + (1, 0) ∈ C' then termOnD Δ a h D (c', β) else 0)
        rw [hstep1]
        refine Finset.sum_congr rfl fun c _ => ?_
        exact Fintype.sum_equiv rotDir
          (fun α => if rotateCell c + step (rotDir α) + (1, 0) ∈ C' then
            termOnD Δ a h D (rotateCell c, rotDir α) else 0)
          (fun β => if rotateCell c + step β + (1, 0) ∈ C' then
            termOnD Δ a h D (rotateCell c, β) else 0)
          (fun _ => rfl)
      rw [hmap]
      symm
      rw [show S₁ = (C' ×ˢ (Finset.univ : Finset (Fin 3))).filter
          (fun b => b.1 + step b.2 + (1, 0) ∈ C') from rfl,
        Finset.sum_filter, Finset.sum_product]
  have hH₂ : embed f₂ (openHamiltonian Δ a C' h) =
      ∑ b ∈ S₂, termOnD Δ a h D b := by
    unfold openHamiltonian
    rw [embed_sum]
    simp_rw [embed_sum]
    trans (∑ c' : C', ∑ β : Fin 3,
      if (c' : Cell) + step β ∈ C' then termOnD Δ a h D ((c' : Cell), β) else 0)
    · refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun β _ => ?_
      by_cases hc : (c' : Cell) + step β ∈ C'
      · rw [dif_pos hc, if_pos hc]
        change embed f₂ (fieldBondTerm Δ a ((fun u : SiteOf D => h (u.1, u.2)) ∘ f₂)
            (c', false) (⟨(c' : Cell) + step β, hc⟩, true)) = _
        rw [embed_fieldBondTerm hf₂ hf₂_snd]
        have h1 : (c' : Cell) ∈ D := Finset.mem_union_left _ c'.2
        have h2 : (c' : Cell) + step β ∈ D := Finset.mem_union_left _ hc
        rw [termOnD_of_mem h1 h2]
      · rw [dif_neg hc, if_neg hc, embed_zero]
    · rw [Finset.sum_coe_sort C' (fun c' => ∑ β : Fin 3,
        if c' + step β ∈ C' then termOnD Δ a h D (c', β) else 0)]
      symm
      rw [show S₂ = (C' ×ˢ (Finset.univ : Finset (Fin 3))).filter
          (fun b => b.1 + step b.2 ∈ C') from rfl,
        Finset.sum_filter, Finset.sum_product]
  have hS1_sub : S₁ \ S₂ ⊆ leavingBonds C' := by
    intro b hb
    simp only [S₁, S₂, leavingBonds, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true, not_and] at hb ⊢
    exact ⟨hb.1.1, hb.2 hb.1.1⟩
  have hcard1 : (S₁ \ S₂).card ≤ 3 * (boundaryCells C').card :=
    (Finset.card_le_card hS1_sub).trans (card_leavingBonds_le C')
  have hS2_sub : (S₂ \ S₁).map shiftBondEquiv.toEmbedding ⊆
      boundaryCells C' ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro b hb
    rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
    simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, not_and] at hx
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    simp only [boundaryCells, Finset.mem_filter, shiftBondEquiv, Equiv.coe_toEmbedding,
      Equiv.coe_fn_mk]
    exact ⟨hx.1.2, Or.inl (hx.2 hx.1.1)⟩
  have hcard2 : (S₂ \ S₁).card ≤ 3 * (boundaryCells C').card := by
    calc (S₂ \ S₁).card
        = ((S₂ \ S₁).map shiftBondEquiv.toEmbedding).card := (Finset.card_map _).symm
      _ ≤ (boundaryCells C' ×ˢ (Finset.univ : Finset (Fin 3))).card :=
          Finset.card_le_card hS2_sub
      _ = 3 * (boundaryCells C').card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hdiff_energy : ∀ x : (SiteOf D → Bool) → ℂ,
      |energy (embed f₁ (openHamiltonian Δ a C (h ∘ rotateSite)) -
          embed f₂ (openHamiltonian Δ a C' h)) x| ≤
        6 * ((boundaryCells C').card : ℝ) * bondBound Δ a M * normSq x := by
    intro x
    rw [hH₁, hH₂, sum_sub_sum_eq_sdiff, energy_sub, energy_sum, energy_sum]
    have hterm_le : ∀ b : Cell × Fin 3,
        |energy (termOnD Δ a h D b) x| ≤ bondBound Δ a M * normSq x :=
      fun b => abs_energy_termOnD_le Δ a hBM hM0 D b x
    have hb1 : |∑ b ∈ S₁ \ S₂, energy (termOnD Δ a h D b) x| ≤
        ((S₁ \ S₂).card : ℝ) * (bondBound Δ a M * normSq x) := by
      calc |∑ b ∈ S₁ \ S₂, energy (termOnD Δ a h D b) x|
          ≤ ∑ b ∈ S₁ \ S₂, |energy (termOnD Δ a h D b) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ S₁ \ S₂, (bondBound Δ a M * normSq x) :=
            Finset.sum_le_sum fun b _ => hterm_le b
        _ = ((S₁ \ S₂).card : ℝ) * (bondBound Δ a M * normSq x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hb2 : |∑ b ∈ S₂ \ S₁, energy (termOnD Δ a h D b) x| ≤
        ((S₂ \ S₁).card : ℝ) * (bondBound Δ a M * normSq x) := by
      calc |∑ b ∈ S₂ \ S₁, energy (termOnD Δ a h D b) x|
          ≤ ∑ b ∈ S₂ \ S₁, |energy (termOnD Δ a h D b) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ S₂ \ S₁, (bondBound Δ a M * normSq x) :=
            Finset.sum_le_sum fun b _ => hterm_le b
        _ = ((S₂ \ S₁).card : ℝ) * (bondBound Δ a M * normSq x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_cast : ((S₁ \ S₂).card : ℝ) + ((S₂ \ S₁).card : ℝ) ≤
        6 * ((boundaryCells C').card : ℝ) := by
      exact_mod_cast (by omega : (S₁ \ S₂).card + (S₂ \ S₁).card ≤ 6 * (boundaryCells C').card)
    have hnn : 0 ≤ bondBound Δ a M * normSq x :=
      mul_nonneg (bondBound_nonneg Δ a hM0) (normSq_nonneg x)
    calc |(∑ b ∈ S₁ \ S₂, energy (termOnD Δ a h D b) x) -
            (∑ b ∈ S₂ \ S₁, energy (termOnD Δ a h D b) x)|
        ≤ |∑ b ∈ S₁ \ S₂, energy (termOnD Δ a h D b) x| +
          |∑ b ∈ S₂ \ S₁, energy (termOnD Δ a h D b) x| := by
            simpa using abs_sub_le (∑ b ∈ S₁ \ S₂, energy (termOnD Δ a h D b) x) 0
              (∑ b ∈ S₂ \ S₁, energy (termOnD Δ a h D b) x)
      _ ≤ ((S₁ \ S₂).card : ℝ) * (bondBound Δ a M * normSq x) +
          ((S₂ \ S₁).card : ℝ) * (bondBound Δ a M * normSq x) := add_le_add hb1 hb2
      _ = (((S₁ \ S₂).card : ℝ) + ((S₂ \ S₁).card : ℝ)) * (bondBound Δ a M * normSq x) := by
          ring
      _ ≤ (6 * ((boundaryCells C').card : ℝ)) * (bondBound Δ a M * normSq x) :=
          mul_le_mul_of_nonneg_right hcard_cast hnn
      _ = 6 * ((boundaryCells C').card : ℝ) * bondBound Δ a M * normSq x := by ring
  have hge := abs_groundEnergy_sub_le
    (embed f₂ (openHamiltonian Δ a C' h))
    (embed f₁ (openHamiltonian Δ a C (h ∘ rotateSite)) - embed f₂ (openHamiltonian Δ a C' h))
    (6 * ((boundaryCells C').card : ℝ) * bondBound Δ a M)
    hdiff_energy
  have hadd : embed f₂ (openHamiltonian Δ a C' h) +
      (embed f₁ (openHamiltonian Δ a C (h ∘ rotateSite)) - embed f₂ (openHamiltonian Δ a C' h)) =
      embed f₁ (openHamiltonian Δ a C (h ∘ rotateSite)) := by
    abel
  rw [hadd, groundEnergy_embed hf₁, groundEnergy_embed hf₂] at hge
  exact hge

theorem isPeriodicField_comp_rotateSite {h : Site → ℝ} (hh : IsPeriodicField h) :
    IsPeriodicField (h ∘ rotateSite) := by
  obtain ⟨P, hP, hper⟩ := hh
  refine ⟨P, hP, fun c d s => ?_⟩
  change h (rotateSite (c + (P : ℤ) • d, s)) = h (rotateSite (c, s))
  rw [rotateSite_add_zsmul]
  exact hper (rotateSite (c, s)).1 (rotateCell d) (rotateSite (c, s)).2

theorem isEnergyDensity_comp_rotateSite {Δ : ℝ} {a : Comp} {h : Site → ℝ} {e : ℝ}
    (hh : IsPeriodicField h) (he : IsEnergyDensity Δ a h e) :
    IsEnergyDensity Δ a (h ∘ rotateSite) e := by
  obtain ⟨M, hM0, hBM⟩ := hh.exists_bondBounded
  intro C hC
  let C' : ℕ → Finset Cell := fun n => (C n).map rotateCellEquiv.toEmbedding
  have hC' : IsFolner C' := isFolner_map_rotateCell hC
  have hlim' : Tendsto
      (fun n => groundEnergy (openHamiltonian Δ a (C' n) h) / (2 * (C' n).card))
      atTop (𝓝 e) := he C' hC'
  have hdiff : Tendsto
      (fun n => groundEnergy (openHamiltonian Δ a (C n) (h ∘ rotateSite)) / (2 * (C n).card) -
        groundEnergy (openHamiltonian Δ a (C' n) h) / (2 * (C' n).card))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (by simpa [mul_zero] using hC'.2.const_mul (3 * bondBound Δ a M))
    have hcard : (C' n).card = (C n).card := Finset.card_map _
    rw [Real.norm_eq_abs, hcard, ← sub_div, abs_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (C n).card)]
    have hbd := abs_openEnergy_rotate_sub_le Δ a hBM hM0 (C n)
    calc |groundEnergy (openHamiltonian Δ a (C n) (h ∘ rotateSite)) -
            groundEnergy (openHamiltonian Δ a (C' n) h)| / (2 * ((C n).card : ℝ))
        ≤ (6 * ((boundaryCells (C' n)).card : ℝ) * bondBound Δ a M) / (2 * ((C n).card : ℝ)) :=
          div_le_div_of_nonneg_right hbd (by positivity)
      _ = (2 * (3 * bondBound Δ a M * ((boundaryCells (C' n)).card : ℝ))) /
            (2 * ((C n).card : ℝ)) := by
          congr 1
          ring
      _ = (3 * bondBound Δ a M * ((boundaryCells (C' n)).card : ℝ)) / ((C n).card : ℝ) :=
          mul_div_mul_left _ _ (by norm_num)
      _ = (3 * bondBound Δ a M) * (((boundaryCells (C' n)).card : ℝ) / ((C n).card : ℝ)) :=
          mul_div_assoc _ _ _
  have heq : (fun n =>
      (groundEnergy (openHamiltonian Δ a (C n) (h ∘ rotateSite)) / (2 * (C n).card) -
        groundEnergy (openHamiltonian Δ a (C' n) h) / (2 * (C' n).card)) +
      groundEnergy (openHamiltonian Δ a (C' n) h) / (2 * (C' n).card)) =
      fun n => groundEnergy (openHamiltonian Δ a (C n) (h ∘ rotateSite)) / (2 * (C n).card) := by
    ext n
    ring
  simpa [heq, zero_add] using hdiff.add hlim'

end HoneycombXXZ
