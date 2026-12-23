-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.EnergyGeometry

/-!
# Energies of finite pieces with open boundary: bounds, translations, cutting into pieces
-/

@[expose] public section

open scoped Matrix
open Filter Topology
open Matrix

noncomputable section

set_option maxHeartbeats 800000

namespace HoneycombXXZ

private lemma energy_add_aux {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (x : n → ℂ) :
    energy (A + B) x = energy A x + energy B x := by
  simp [energy, Matrix.add_mulVec, dotProduct_add]

private lemma energy_sub_aux {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (x : n → ℂ) :
    energy (A - B) x = energy A x - energy B x := by
  simp [energy, Matrix.sub_mulVec, dotProduct_sub]

private lemma energy_real_smul_aux {n : Type*} [Fintype n]
    (c : ℝ) (A : Matrix n n ℂ) (x : n → ℂ) :
    energy ((c : ℂ) • A) x = c * energy A x := by
  simp [energy, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re]

private lemma energy_one_aux {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℂ) :
    energy (1 : Matrix n n ℂ) x = normSq x := by
  simp [energy, normSq]

private lemma energy_sum_aux {n : Type*} [Fintype n] {ι : Type*}
    (s : Finset ι) (A : ι → Matrix n n ℂ) (x : n → ℂ) :
    energy (∑ i ∈ s, A i) x = ∑ i ∈ s, energy (A i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [energy]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, energy_add_aux, ih]

private lemma abs_energy_sum_aux {n : Type*} [Fintype n]
    {ι : Type*} [Fintype ι] (A : ι → Matrix n n ℂ) (x : n → ℂ)
    {b : ℝ} (hA : ∀ i, |energy (A i) x| ≤ b) :
    |energy (∑ i, A i) x| ≤ (Fintype.card ι : ℝ) * b := by
  classical
  rw [energy_sum_aux]
  calc
    |∑ i, energy (A i) x| ≤ ∑ i, |energy (A i) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, b :=
      Finset.sum_le_sum (fun i _ => hA i)
    _ = (Fintype.card ι : ℝ) * b := by
      simp [nsmul_eq_mul]

private lemma abs_energy_staggered_aux {G : Type*}
    [Fintype G] [DecidableEq G] (a : Comp) (u : SiteOf G)
    (x : (SiteOf G → Bool) → ℂ) :
    |energy (staggered a u) x| ≤ 1 / 2 * normSq x := by
  rw [staggered, energy_real_smul_aux, abs_mul]
  have hsign : |sublatticeSign u.2| = 1 := by
    cases u.2 <;> norm_num [sublatticeSign]
  rw [hsign, one_mul]
  exact abs_energy_spin_le a.axis u x

/-- The quadratic form of one bond term. -/
theorem abs_energy_fieldBondTerm_le {G : Type*} [Fintype G] [DecidableEq G] (Δ : ℝ) (a : Comp)
    (h : SiteOf G → ℝ) {u v : SiteOf G} (huv : u.2 ≠ v.2) {M : ℝ} (hM : |h u - h v| ≤ M)
    (x : (SiteOf G → Bool) → ℂ) :
    |energy (fieldBondTerm Δ a h u v) x| ≤ bondBound Δ a M * normSq x := by
  have huv' : u ≠ v := by
    intro huv_eq
    exact huv (congrArg Prod.snd huv_eq)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hn : 0 ≤ normSq x := normSq_nonneg x
  have hd2 : (h u - h v) ^ 2 ≤ M ^ 2 := by
    calc
      (h u - h v) ^ 2 = |h u - h v| * |h u - h v| := by
        simpa only [pow_two] using (sq_abs (h u - h v)).symm
      _ ≤ M * M :=
        mul_le_mul hM hM (abs_nonneg _) hM0
      _ = M ^ 2 := by ring
  have hs :
      |energy (staggered a u - staggered a v) x| ≤ normSq x := by
    rw [energy_sub_aux]
    calc
      |energy (staggered a u) x - energy (staggered a v) x|
          ≤ |energy (staggered a u) x| + |energy (staggered a v) x| :=
        abs_sub _ _
      _ ≤ 1 / 2 * normSq x + 1 / 2 * normSq x :=
        add_le_add
          (abs_energy_staggered_aux a u x)
          (abs_energy_staggered_aux a v x)
      _ = normSq x := by ring
  have hb :
      |energy (bondTerm Δ u v) x| ≤ (2 + |Δ|) / 4 * normSq x := by
    rw [bondTerm, energy_add_aux, energy_add_aux, energy_real_smul_aux]
    calc
      |energy (spin .X u * spin .X v) x +
          energy (spin .Y u * spin .Y v) x +
          Δ * energy (spin .Z u * spin .Z v) x|
          ≤ (|energy (spin .X u * spin .X v) x| +
              |energy (spin .Y u * spin .Y v) x|) +
              |Δ * energy (spin .Z u * spin .Z v) x| :=
        (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) (le_refl _))
      _ = |energy (spin .X u * spin .X v) x| +
          |energy (spin .Y u * spin .Y v) x| +
          |Δ| * |energy (spin .Z u * spin .Z v) x| := by
        rw [abs_mul]
      _ ≤ 1 / 4 * normSq x + 1 / 4 * normSq x +
          |Δ| * (1 / 4 * normSq x) :=
        add_le_add
          (add_le_add
            (abs_energy_spin_mul_spin_le .X huv' x)
            (abs_energy_spin_mul_spin_le .Y huv' x))
          (mul_le_mul_of_nonneg_left
            (abs_energy_spin_mul_spin_le .Z huv' x)
            (abs_nonneg Δ))
      _ = (2 + |Δ|) / 4 * normSq x := by ring
  have hl :
      |energy
          (((a.coupling Δ * (h u - h v) : ℝ) : ℂ) •
            (staggered a u - staggered a v)) x|
        ≤ |a.coupling Δ| * M * normSq x := by
    rw [energy_real_smul_aux, abs_mul, abs_mul]
    calc
      |a.coupling Δ| * |h u - h v| *
          |energy (staggered a u - staggered a v) x|
          ≤ (|a.coupling Δ| * |h u - h v|) * normSq x :=
        mul_le_mul_of_nonneg_left hs
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ |a.coupling Δ| * M * normSq x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM (abs_nonneg _)) hn
  have hc :
      |energy
          (((a.coupling Δ / 2 * (h u - h v) ^ 2 : ℝ) : ℂ) •
            (1 : Op (SiteOf G))) x|
        ≤ (|a.coupling Δ| / 2 * M ^ 2) * normSq x := by
    rw [energy_real_smul_aux, energy_one_aux, abs_mul, abs_of_nonneg hn]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (h u - h v))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd2 (by positivity)) hn
  calc
    |energy (fieldBondTerm Δ a h u v) x|
        = |energy (bondTerm Δ u v) x -
            energy
              (((a.coupling Δ * (h u - h v) : ℝ) : ℂ) •
                (staggered a u - staggered a v)) x +
            energy
              (((a.coupling Δ / 2 * (h u - h v) ^ 2 : ℝ) : ℂ) •
                (1 : Op (SiteOf G))) x| := by
      rw [fieldBondTerm, energy_add_aux, energy_sub_aux]
    _ ≤ |energy (bondTerm Δ u v) x| +
        |energy
          (((a.coupling Δ * (h u - h v) : ℝ) : ℂ) •
            (staggered a u - staggered a v)) x| +
        |energy
          (((a.coupling Δ / 2 * (h u - h v) ^ 2 : ℝ) : ℂ) •
            (1 : Op (SiteOf G))) x| :=
      (abs_add_le _ _).trans
        (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ (2 + |Δ|) / 4 * normSq x +
        |a.coupling Δ| * M * normSq x +
        (|a.coupling Δ| / 2 * M ^ 2) * normSq x :=
      add_le_add (add_le_add hb hl) hc
    _ = bondBound Δ a M * normSq x := by
      unfold bondBound
      ring

private lemma abs_energy_openHamiltonian_aux
    {Δ : ℝ} {a : Comp} {h : Site → ℝ} {M : ℝ}
    (hM : BondBounded h M) (C : Finset Cell)
    (x : (SiteOf C → Bool) → ℂ) :
    |energy (openHamiltonian Δ a C h) x|
      ≤ (3 * bondBound Δ a M * (C.card : ℝ)) * normSq x := by
  classical
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (0, 0) (0 : Fin 3))
  have hB : 0 ≤ bondBound Δ a M := by
    unfold bondBound
    positivity
  have houter :
      |energy (openHamiltonian Δ a C h) x|
        ≤ (Fintype.card C : ℝ) *
          ((Fintype.card (Fin 3) : ℝ) * (bondBound Δ a M * normSq x)) := by
    unfold openHamiltonian
    apply abs_energy_sum_aux
    intro c
    apply abs_energy_sum_aux
    intro α
    split_ifs with hc
    · exact abs_energy_fieldBondTerm_le (G := C) Δ a
        (fun u : SiteOf C => h (u.1, u.2))
        (u := (c, false))
        (v := (⟨(c : Cell) + step α, hc⟩, true))
        (by simp) (hM (c : Cell) α) x
    · simpa [energy] using (mul_nonneg hB (normSq_nonneg x))
  calc
    |energy (openHamiltonian Δ a C h) x|
        ≤ (Fintype.card C : ℝ) *
          ((Fintype.card (Fin 3) : ℝ) * (bondBound Δ a M * normSq x)) :=
      houter
    _ = (3 * bondBound Δ a M * (C.card : ℝ)) * normSq x := by
      simp <;> ring

theorem abs_openEnergy_le {Δ : ℝ} {a : Comp} {h : Site → ℝ} {M : ℝ} (hM : BondBounded h M)
    (C : Finset Cell) : |openEnergy Δ a h C| ≤ 3 * bondBound Δ a M * C.card := by
  classical
  have hzero : groundEnergy (0 : Op (SiteOf C)) = 0 := by
    simpa using
      (groundEnergy_smul_one (n := (SiteOf C → Bool)) (0 : ℝ))
  have hb := abs_groundEnergy_sub_le
    (0 : Op (SiteOf C)) (openHamiltonian Δ a C h)
    (3 * bondBound Δ a M * (C.card : ℝ))
    (fun x => abs_energy_openHamiltonian_aux hM C x)
  simpa only [zero_add, hzero, sub_zero, openEnergy] using hb

private lemma embed_sub_aux {W V : Type*} (f : W → V) (A B : Op W) :
    embed f (A - B) = embed f A - embed f B := by
  classical
  ext s t
  change embed f (A - B) s t = embed f A s t - embed f B s t
  by_cases hs : ∀ v, v ∉ Set.range f → s v = t v
  · simp only [embed_apply_of f (A - B) hs,
      embed_apply_of f A hs, embed_apply_of f B hs, Matrix.sub_apply]
  · simp only [embed_apply_of_not f (A - B) hs,
      embed_apply_of_not f A hs, embed_apply_of_not f B hs, sub_self]

private lemma embed_sum_aux {W V ι : Type*}
    (f : W → V) (s : Finset ι) (A : ι → Op W) :
    embed f (∑ i ∈ s, A i) = ∑ i ∈ s, embed f (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [embed_zero]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, embed_add, ih]

private lemma embed_fieldBondTerm_aux {G H : Type*}
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (f : G → H) (hf : Function.Injective f) (Δ : ℝ) (a : Comp)
    (h : SiteOf H → ℝ) (u v : SiteOf G) :
    embed (fun w : SiteOf G => (f w.1, w.2))
        (fieldBondTerm Δ a (fun w : SiteOf G => h (f w.1, w.2)) u v) =
      fieldBondTerm Δ a h (f u.1, u.2) (f v.1, v.2) := by
  have hF : Function.Injective (fun w : SiteOf G => (f w.1, w.2)) := by
    intro w z hwz
    exact Prod.ext
      (hf (congrArg (fun q : SiteOf H => q.1) hwz))
      (congrArg (fun q : SiteOf H => q.2) hwz)
  simp only [fieldBondTerm, bondTerm, staggered, embed_add, embed_sub_aux,
    embed_smul, embed_mul hF, embed_spin hF, embed_one] <;> rfl

/-- Translating the finite set by a period of the field keeps the energy. -/
theorem openEnergy_translate (Δ : ℝ) (a : Comp) (h : Site → ℝ) (d : Cell)
    (hd : ∀ c s, h (c + d, s) = h (c, s)) (C : Finset Cell) :
    openEnergy Δ a h (C.map (Equiv.addRight d).toEmbedding) = openEnergy Δ a h C := by
  classical
  let D := C.map (Equiv.addRight d).toEmbedding
  let f : C → D := fun c =>
    ⟨(c : Cell) + d, Finset.mem_map.mpr ⟨(c : Cell), c.property, rfl⟩⟩
  have hf : Function.Injective f := by
    intro c c' hcc
    apply Subtype.ext
    have hv := congrArg (fun z : D => (z : Cell)) hcc
    change (c : Cell) + d = (c' : Cell) + d at hv
    exact add_right_cancel hv
  have hfs : Function.Surjective f := by
    intro c
    obtain ⟨x, hx, hxc⟩ := Finset.mem_map.mp c.property
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    exact hxc
  let e : C ≃ D := Equiv.ofBijective f ⟨hf, hfs⟩
  have he (c : C) : (e c : Cell) = (c : Cell) + d := by
    rfl
  let F : SiteOf C → SiteOf D := fun u => (e u.1, u.2)
  have hF : Function.Injective F := by
    intro u v huv
    have hfst : e u.1 = e v.1 :=
      congrArg (fun q : SiteOf D => q.1) huv
    have hsnd : u.2 = v.2 :=
      congrArg (fun q : SiteOf D => q.2) huv
    exact Prod.ext (e.injective hfst) hsnd
  have hmem (c : C) (α : Fin 3) :
      (e c : Cell) + step α ∈ D ↔ (c : Cell) + step α ∈ C := by
    rw [he]
    have hcomm :
        ((c : Cell) + d) + step α = ((c : Cell) + step α) + d := by
      abel
    rw [hcomm]
    change ((c : Cell) + step α) + d ∈
      C.map (Equiv.addRight d).toEmbedding ↔ (c : Cell) + step α ∈ C
    constructor
    · intro hm
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp hm
      change x + d = ((c : Cell) + step α) + d at hxeq
      have hx' : x = (c : Cell) + step α := add_right_cancel hxeq
      simpa only [hx'] using hx
    · intro hm
      exact Finset.mem_map.mpr ⟨(c : Cell) + step α, hm, rfl⟩
  have hfield :
      (fun u : SiteOf C => h (u.1, u.2)) =
        (fun u : SiteOf C => h ((e u.1 : Cell), u.2)) := by
    funext u
    rw [he]
    exact (hd (u.1 : Cell) u.2).symm
  let B (E : Finset Cell) (c : E) (α : Fin 3) : Op (SiteOf E) :=
    if hc : (c : Cell) + step α ∈ E then
      fieldBondTerm Δ a (fun u : SiteOf E => h (u.1, u.2))
        (c, false) (⟨(c : Cell) + step α, hc⟩, true)
    else 0
  have hH :
      embed F (openHamiltonian Δ a C h) = openHamiltonian Δ a D h := by
    change embed F (∑ c : C, ∑ α : Fin 3, B C c α) =
      ∑ c : D, ∑ α : Fin 3, B D c α
    rw [embed_sum_aux]
    rw [← Equiv.sum_comp e (fun c : D => ∑ α : Fin 3, B D c α)]
    apply Finset.sum_congr rfl
    intro c _
    rw [embed_sum_aux]
    apply Finset.sum_congr rfl
    intro α _
    by_cases hc : (c : Cell) + step α ∈ C
    · have hce : (e c : Cell) + step α ∈ D := (hmem c α).mpr hc
      have ht :
          e (⟨(c : Cell) + step α, hc⟩ : C) =
            (⟨(e c : Cell) + step α, hce⟩ : D) := by
        apply Subtype.ext
        change (e (⟨(c : Cell) + step α, hc⟩ : C) : Cell) =
          (e c : Cell) + step α
        simp only [he]
        change ((c : Cell) + step α) + d =
          ((c : Cell) + d) + step α
        abel
      simp only [B, dif_pos hc, dif_pos hce]
      dsimp only [F]
      rw [hfield]
      have hb := embed_fieldBondTerm_aux (G := C) (H := D)
        (fun z => e z) e.injective Δ a
        (fun u : SiteOf D => h (u.1, u.2))
        (c, false) (⟨(c : Cell) + step α, hc⟩, true)
      simpa only [ht] using hb
    · have hce : (e c : Cell) + step α ∉ D := by
        intro hm
        exact hc ((hmem c α).mp hm)
      simp only [B, dif_neg hc, dif_neg hce, embed_zero]
  change groundEnergy (openHamiltonian Δ a D h) =
    groundEnergy (openHamiltonian Δ a C h)
  rw [← hH, groundEnergy_embed hF]

private lemma groundEnergy_embed_add_eq_aux
    {U V W : Type*}
    [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {f : W → V} {g : U → V}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ w u, f w ≠ g u) (A : Op W) (B : Op U) :
    groundEnergy (embed f A + embed g B) =
      groundEnergy A + groundEnergy B := by
  apply le_antisymm (groundEnergy_embed_add_le hf hg hfg A B)
  have hlow := groundEnergy_add_le (embed f A) (embed g B)
  simpa only [groundEnergy_embed hf, groundEnergy_embed hg] using hlow

private lemma groundEnergy_embed_sum_fin_aux (k : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {W : Fin k → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
      (f : ∀ i, W i → V)
      (hf : ∀ i, Function.Injective (f i))
      (hfg : ∀ i j, i ≠ j → ∀ w u, f i w ≠ f j u)
      (A : ∀ i, Op (W i)),
      groundEnergy (∑ i, embed (f i) (A i)) = ∑ i, groundEnergy (A i) := by
  classical
  induction k with
  | zero =>
      intro V _ _ W _ _ f hf hfg A
      simp only [Fin.sum_univ_zero]
      simpa using (groundEnergy_smul_one (n := V → Bool) (0 : ℝ))
  | succ k ih =>
      intro V _ _ W _ _ f hf hfg A
      let T := {v : V // v ∉ Set.range (f 0)}
      let g : T → V := Subtype.val
      have hg : Function.Injective g := Subtype.val_injective
      let f' : ∀ i : Fin k, W i.succ → T := fun i w =>
        ⟨f i.succ w, by
          rintro ⟨z, hz⟩
          exact hfg 0 i.succ (by
            intro h
            have hv := congrArg (fun j : Fin (k + 1) => (j : ℕ)) h
            change 0 = (i : ℕ) + 1 at hv
            omega) z w hz⟩
      have hf' : ∀ i, Function.Injective (f' i) := by
        intro i w z hwz
        exact hf i.succ (congrArg (fun q : T => (q : V)) hwz)
      have hfg' :
          ∀ i j : Fin k, i ≠ j → ∀ w u, f' i w ≠ f' j u := by
        intro i j hij w u hwu
        exact hfg i.succ j.succ (by simpa using hij) w u
          (congrArg (fun q : T => (q : V)) hwu)
      have hdis : ∀ w u, f 0 w ≠ g u := by
        intro w u hwu
        exact u.property ⟨w, hwu⟩
      have hsum :
          embed g (∑ i : Fin k, embed (f' i) (A i.succ)) =
            ∑ i : Fin k, embed (f i.succ) (A i.succ) := by
        rw [embed_sum_aux]
        apply Finset.sum_congr rfl
        intro i _
        rw [embed_embed hg]
        rfl
      simp only [Fin.sum_univ_succ]
      rw [← hsum, groundEnergy_embed_add_eq_aux (hf 0) hg hdis]
      rw [ih f' hf' hfg' (fun i => A i.succ)]

private lemma groundEnergy_embed_sum_aux
    {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (f : ∀ i, W i → V)
    (hf : ∀ i, Function.Injective (f i))
    (hfg : ∀ i j, i ≠ j → ∀ w u, f i w ≠ f j u)
    (A : ∀ i, Op (W i)) :
    groundEnergy (∑ i, embed (f i) (A i)) = ∑ i, groundEnergy (A i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hh := groundEnergy_embed_sum_fin_aux (Fintype.card ι)
    (V := V) (W := fun i => W (e i))
    (fun i => f (e i))
    (fun i => hf (e i))
    (fun i j hij w u =>
      hfg (e i) (e j) (fun heq => hij (e.injective heq)) w u)
    (fun i => A (e i))
  calc
    groundEnergy (∑ i : ι, embed (f i) (A i)) =
        groundEnergy
          (∑ i : Fin (Fintype.card ι), embed (f (e i)) (A (e i))) :=
      congrArg (fun B : Op V => groundEnergy B)
        (Equiv.sum_comp e (fun i : ι => embed (f i) (A i))).symm
    _ = ∑ i : Fin (Fintype.card ι), groundEnergy (A (e i)) := hh
    _ = ∑ i : ι, groundEnergy (A i) :=
      Equiv.sum_comp e (fun i : ι => groundEnergy (A i))

private def cutCellInclusion_aux {ι : Type*} [DecidableEq ι]
    (C : Finset Cell) (p : Cell → ι) (i : ι) :
    (C.filter fun c => p c = i) → C :=
  fun c => ⟨(c : Cell), (Finset.mem_filter.mp c.property).1⟩

private lemma cutCellInclusion_injective_aux {ι : Type*} [DecidableEq ι]
    (C : Finset Cell) (p : Cell → ι) (i : ι) :
    Function.Injective (cutCellInclusion_aux C p i) := by
  intro c d hcd
  apply Subtype.ext
  exact congrArg (fun z : C => (z : Cell)) hcd

private def cutSiteInclusion_aux {ι : Type*} [DecidableEq ι]
    (C : Finset Cell) (p : Cell → ι) (i : ι) :
    SiteOf (C.filter fun c => p c = i) → SiteOf C :=
  fun u => (cutCellInclusion_aux C p i u.1, u.2)

private lemma cutSiteInclusion_injective_aux {ι : Type*} [DecidableEq ι]
    (C : Finset Cell) (p : Cell → ι) (i : ι) :
    Function.Injective (cutSiteInclusion_aux C p i) := by
  intro u v huv
  exact Prod.ext
    (cutCellInclusion_injective_aux C p i
      (congrArg (fun z : SiteOf C => z.1) huv))
    (congrArg (fun z : SiteOf C => z.2) huv)

private lemma cutSiteInclusion_ne_aux {ι : Type*} [DecidableEq ι]
    (C : Finset Cell) (p : Cell → ι) {i j : ι} (hij : i ≠ j)
    (u : SiteOf (C.filter fun c => p c = i))
    (v : SiteOf (C.filter fun c => p c = j)) :
    cutSiteInclusion_aux C p i u ≠ cutSiteInclusion_aux C p j v := by
  intro huv
  apply hij
  have hcell : (u.1 : Cell) = (v.1 : Cell) :=
    congrArg (fun z : SiteOf C => (z.1 : Cell)) huv
  have hu : p (u.1 : Cell) = i := (Finset.mem_filter.mp u.1.property).2
  have hv : p (v.1 : Cell) = j := (Finset.mem_filter.mp v.1.property).2
  exact hu.symm.trans ((congrArg p hcell).trans hv)

private def ambientBond_aux (Δ : ℝ) (a : Comp) (h : Site → ℝ)
    (C : Finset Cell) (b : Cell × Fin 3) : Op (SiteOf C) :=
  if hb : b.1 ∈ C ∧ b.1 + step b.2 ∈ C then
    fieldBondTerm Δ a (fun u : SiteOf C => h (u.1, u.2))
      (⟨b.1, hb.1⟩, false) (⟨b.1 + step b.2, hb.2⟩, true)
  else 0

private lemma abs_energy_ambientBond_aux
    {Δ : ℝ} {a : Comp} {h : Site → ℝ} {M : ℝ}
    (hM : BondBounded h M) (C : Finset Cell) (b : Cell × Fin 3)
    (x : (SiteOf C → Bool) → ℂ) :
    |energy (ambientBond_aux Δ a h C b) x| ≤ bondBound Δ a M * normSq x := by
  classical
  unfold ambientBond_aux
  split_ifs with hb
  · exact abs_energy_fieldBondTerm_le Δ a
      (fun u : SiteOf C => h (u.1, u.2))
      (u := (⟨b.1, hb.1⟩, false))
      (v := (⟨b.1 + step b.2, hb.2⟩, true))
      (by simp) (hM b.1 b.2) x
  · have hM0 : 0 ≤ M :=
      (abs_nonneg _).trans (hM (0, 0) (0 : Fin 3))
    have hB : 0 ≤ bondBound Δ a M := by
      unfold bondBound
      positivity
    simpa [energy] using mul_nonneg hB (normSq_nonneg x)

private lemma openHamiltonian_eq_sum_ambientBond_aux
    (Δ : ℝ) (a : Comp) (h : Site → ℝ) (C : Finset Cell) :
    openHamiltonian Δ a C h =
      ∑ b ∈ C ×ˢ Finset.univ, ambientBond_aux Δ a h C b := by
  classical
  unfold openHamiltonian
  rw [Finset.sum_product, ← Finset.sum_coe_sort C]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro α _
  simp only [ambientBond_aux, c.property, true_and]

private lemma embed_ambientBond_piece_aux
    {ι : Type*} [DecidableEq ι]
    (Δ : ℝ) (a : Comp) (h : Site → ℝ)
    (C : Finset Cell) (p : Cell → ι) (i : ι) (b : Cell × Fin 3) :
    embed (cutSiteInclusion_aux C p i)
        (ambientBond_aux Δ a h (C.filter fun c => p c = i) b) =
      if p b.1 = i ∧ p (b.1 + step b.2) = i then
        ambientBond_aux Δ a h C b
      else 0 := by
  classical
  let P := C.filter fun c => p c = i
  by_cases hb : b.1 ∈ P ∧ b.1 + step b.2 ∈ P
  · have hb0 : b.1 ∈ C ∧ p b.1 = i := Finset.mem_filter.mp hb.1
    have hb1 : b.1 + step b.2 ∈ C ∧ p (b.1 + step b.2) = i :=
      Finset.mem_filter.mp hb.2
    have hc : b.1 ∈ C ∧ b.1 + step b.2 ∈ C := ⟨hb0.1, hb1.1⟩
    have hi : p b.1 = i ∧ p (b.1 + step b.2) = i := ⟨hb0.2, hb1.2⟩
    rw [if_pos hi]
    dsimp only [P] at hb
    simp only [ambientBond_aux, dif_pos hb, dif_pos hc]
    have hh := embed_fieldBondTerm_aux (G := P) (H := C)
      (cutCellInclusion_aux C p i)
      (cutCellInclusion_injective_aux C p i)
      Δ a (fun u : SiteOf C => h (u.1, u.2))
      (⟨b.1, hb.1⟩, false) (⟨b.1 + step b.2, hb.2⟩, true)
    exact hh
  · have hz :
        ambientBond_aux Δ a h (C.filter fun c => p c = i) b = 0 := by
      unfold ambientBond_aux
      exact dif_neg hb
    rw [hz, embed_zero]
    by_cases hi : p b.1 = i ∧ p (b.1 + step b.2) = i
    · rw [if_pos hi]
      have hc : ¬ (b.1 ∈ C ∧ b.1 + step b.2 ∈ C) := by
        intro hc
        apply hb
        exact ⟨Finset.mem_filter.mpr ⟨hc.1, hi.1⟩,
          Finset.mem_filter.mpr ⟨hc.2, hi.2⟩⟩
      simp only [ambientBond_aux, dif_neg hc]
    · rw [if_neg hi]

private lemma embed_openHamiltonian_piece_aux
    {ι : Type*} [DecidableEq ι]
    (Δ : ℝ) (a : Comp) (h : Site → ℝ)
    (C : Finset Cell) (p : Cell → ι) (i : ι) :
    embed (cutSiteInclusion_aux C p i)
        (openHamiltonian Δ a (C.filter fun c => p c = i) h) =
      ∑ b ∈ C ×ˢ Finset.univ,
        if p b.1 = i ∧ p (b.1 + step b.2) = i then
          ambientBond_aux Δ a h C b
        else 0 := by
  classical
  let P := C.filter fun c => p c = i
  have hsub :
      P ×ˢ (Finset.univ : Finset (Fin 3)) ⊆
        C ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro b hb
    have hm := Finset.mem_product.mp hb
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hm.1).1, hm.2⟩
  rw [openHamiltonian_eq_sum_ambientBond_aux, embed_sum_aux]
  calc
    (∑ b ∈ P ×ˢ Finset.univ,
        embed (cutSiteInclusion_aux C p i) (ambientBond_aux Δ a h P b)) =
        ∑ b ∈ C ×ˢ Finset.univ,
          embed (cutSiteInclusion_aux C p i) (ambientBond_aux Δ a h P b) := by
      apply Finset.sum_subset hsub
      intro b hb hnot
      have hb0 : b.1 ∉ P := by
        intro hm
        exact hnot (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩)
      have hpair : ¬ (b.1 ∈ P ∧ b.1 + step b.2 ∈ P) := by
        intro hm
        exact hb0 hm.1
      simp only [ambientBond_aux, dif_neg hpair, embed_zero]
    _ = ∑ b ∈ C ×ˢ Finset.univ,
        if p b.1 = i ∧ p (b.1 + step b.2) = i then
          ambientBond_aux Δ a h C b
        else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      exact embed_ambientBond_piece_aux Δ a h C p i b

private def cutHamiltonian_aux {ι : Type*} [DecidableEq ι]
    (Δ : ℝ) (a : Comp) (h : Site → ℝ) (C : Finset Cell) (p : Cell → ι) :
    Op (SiteOf C) :=
  ∑ i : C.image p,
    embed (cutSiteInclusion_aux C p (i : ι))
      (openHamiltonian Δ a (C.filter fun c => p c = (i : ι)) h)

private lemma cutHamiltonian_eq_sum_aux
    {ι : Type*} [DecidableEq ι]
    (Δ : ℝ) (a : Comp) (h : Site → ℝ) (C : Finset Cell) (p : Cell → ι) :
    cutHamiltonian_aux Δ a h C p =
      ∑ b ∈ C ×ˢ Finset.univ,
        if p b.1 = p (b.1 + step b.2) then ambientBond_aux Δ a h C b else 0 := by
  classical
  unfold cutHamiltonian_aux
  simp_rw [embed_openHamiltonian_piece_aux]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have hbC : b.1 ∈ C := (Finset.mem_product.mp hb).1
  have hpi : p b.1 ∈ C.image p :=
    Finset.mem_image.mpr ⟨b.1, hbC, rfl⟩
  by_cases hs : p b.1 = p (b.1 + step b.2)
  · rw [if_pos hs]
    let i0 : C.image p := ⟨p b.1, hpi⟩
    calc
      (∑ i : C.image p,
          if p b.1 = (i : ι) ∧ p (b.1 + step b.2) = (i : ι) then
            ambientBond_aux Δ a h C b
          else 0) =
          if p b.1 = (i0 : ι) ∧ p (b.1 + step b.2) = (i0 : ι) then
            ambientBond_aux Δ a h C b
          else 0 := by
        apply Finset.sum_eq_single i0
        · intro j _ hji
          apply if_neg
          rintro ⟨hj, _⟩
          apply hji
          apply Subtype.ext
          exact hj.symm
        · intro hnot
          exact (hnot (Finset.mem_univ i0)).elim
      _ = ambientBond_aux Δ a h C b := by
        simp [i0, hs]
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    rintro ⟨h1, h2⟩
    exact hs (h1.trans h2.symm)

private def cutBonds_aux {ι : Type*} [DecidableEq ι]
    (C : Finset Cell) (p : Cell → ι) : Finset (Cell × Fin 3) :=
  (C ×ˢ Finset.univ).filter fun b =>
    b.1 + step b.2 ∈ C ∧ p b.1 ≠ p (b.1 + step b.2)

private def cutRemainder_aux {ι : Type*} [DecidableEq ι]
    (Δ : ℝ) (a : Comp) (h : Site → ℝ) (C : Finset Cell) (p : Cell → ι) :
    Op (SiteOf C) :=
  ∑ b : cutBonds_aux C p, ambientBond_aux Δ a h C (b : Cell × Fin 3)

private lemma openHamiltonian_cut_decomposition_aux
    {ι : Type*} [DecidableEq ι]
    (Δ : ℝ) (a : Comp) (h : Site → ℝ) (C : Finset Cell) (p : Cell → ι) :
    openHamiltonian Δ a C h =
      cutHamiltonian_aux Δ a h C p + cutRemainder_aux Δ a h C p := by
  classical
  have hR :
      cutRemainder_aux Δ a h C p =
        ∑ b ∈ C ×ˢ Finset.univ,
          if b.1 + step b.2 ∈ C ∧ p b.1 ≠ p (b.1 + step b.2) then
            ambientBond_aux Δ a h C b
          else 0 := by
    unfold cutRemainder_aux
    rw [Finset.sum_coe_sort]
    unfold cutBonds_aux
    rw [Finset.sum_filter]
  rw [openHamiltonian_eq_sum_ambientBond_aux, cutHamiltonian_eq_sum_aux,
    hR, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hs : p b.1 = p (b.1 + step b.2)
  · simp [hs]
  · by_cases hn : b.1 + step b.2 ∈ C
    · simp [hs, hn]
    · have hz : ambientBond_aux Δ a h C b = 0 := by
        unfold ambientBond_aux
        apply dif_neg
        intro hc
        exact hn hc.2
      simp [hs, hn, hz]

private lemma abs_energy_cutRemainder_aux
    {ι : Type*} [DecidableEq ι]
    {Δ : ℝ} {a : Comp} {h : Site → ℝ} {M : ℝ}
    (hM : BondBounded h M) (C : Finset Cell) (p : Cell → ι)
    (x : (SiteOf C → Bool) → ℂ) :
    |energy (cutRemainder_aux Δ a h C p) x| ≤
      (bondBound Δ a M * ((cutBonds_aux C p).card : ℝ)) * normSq x := by
  classical
  unfold cutRemainder_aux
  calc
    |energy
        (∑ b : cutBonds_aux C p, ambientBond_aux Δ a h C (b : Cell × Fin 3)) x|
        ≤ (Fintype.card (cutBonds_aux C p) : ℝ) *
          (bondBound Δ a M * normSq x) :=
      abs_energy_sum_aux
        (fun b : cutBonds_aux C p => ambientBond_aux Δ a h C (b : Cell × Fin 3))
        x (fun b => abs_energy_ambientBond_aux hM C (b : Cell × Fin 3) x)
    _ = (bondBound Δ a M * ((cutBonds_aux C p).card : ℝ)) * normSq x := by
      simp <;> ring

private lemma groundEnergy_cutHamiltonian_aux
    {ι : Type*} [DecidableEq ι]
    (Δ : ℝ) (a : Comp) (h : Site → ℝ) (C : Finset Cell) (p : Cell → ι) :
    groundEnergy (cutHamiltonian_aux Δ a h C p) =
      ∑ i ∈ C.image p, openEnergy Δ a h (C.filter fun c => p c = i) := by
  classical
  unfold cutHamiltonian_aux
  have hh := groundEnergy_embed_sum_aux
    (fun i : C.image p => cutSiteInclusion_aux C p (i : ι))
    (fun i => cutSiteInclusion_injective_aux C p (i : ι))
    (fun i j hij u v =>
      cutSiteInclusion_ne_aux C p
        (fun heq => hij (Subtype.ext heq)) u v)
    (fun i : C.image p =>
      openHamiltonian Δ a (C.filter fun c => p c = (i : ι)) h)
  exact hh.trans
    (Finset.sum_coe_sort (C.image p)
      (fun i : ι =>
        groundEnergy (openHamiltonian Δ a (C.filter fun c => p c = i) h)))

/-- Cutting a finite set `C` into the pieces on which the label `p` is constant changes the energy
by at most `bondBound` for each bond between two different pieces. -/
theorem abs_openEnergy_sub_sum_le {ι : Type*} [DecidableEq ι] {Δ : ℝ} {a : Comp} {h : Site → ℝ}
    {M : ℝ} (hM : BondBounded h M) (C : Finset Cell) (p : Cell → ι) :
    |openEnergy Δ a h C - ∑ i ∈ C.image p, openEnergy Δ a h (C.filter fun c => p c = i)|
      ≤ bondBound Δ a M *
        ((C ×ˢ Finset.univ).filter fun b : Cell × Fin 3 =>
          b.1 + step b.2 ∈ C ∧ p b.1 ≠ p (b.1 + step b.2)).card := by
  classical
  have hp := abs_groundEnergy_sub_le
    (cutHamiltonian_aux Δ a h C p)
    (cutRemainder_aux Δ a h C p)
    (bondBound Δ a M * ((cutBonds_aux C p).card : ℝ))
    (fun x => abs_energy_cutRemainder_aux hM C p x)
  rw [← openHamiltonian_cut_decomposition_aux Δ a h C p,
    groundEnergy_cutHamiltonian_aux Δ a h C p] at hp
  simpa only [openEnergy, cutBonds_aux] using hp

end HoneycombXXZ
