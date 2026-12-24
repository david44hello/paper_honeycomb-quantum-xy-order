-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.ClusterPositive
public import HoneycombXXZ.Embed

/-!
# Local terms as spin operators

* `LocalTerm.op`: the matrix of a local term as an operator of the spin system.
* `LocalTerm.op_signs`, `LocalTerm.op_swap`: local terms are products of spin operators.
* `LocalTerm.embed_op`: the embedding of a local term is the local term on the images of the sites.
* `hamiltonian_eq`: the matrices in the commutators are four times the Hamiltonian of the cluster.
* `posDef_complex`: a real positive definite matrix is positive definite over the complex numbers.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

section Spins

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The operator of a local term. -/
def LocalTerm.op (t : LocalTerm V) : Op V :=
  t.matrix.map (Int.cast : ℤ → ℂ)

omit [Fintype V] in
theorem agree_iff (v : V) (s t : V → Bool) :
    (∀ w, w ∉ Set.range (fun _ : Unit => v) → s w = t w) ↔ (t = s ∨ t = flipAt [v] s) := by
  constructor
  · intro h
    have h' : ∀ w, w ≠ v → t w = s w := fun w hw =>
      (h w fun ⟨_, hu⟩ => hw hu.symm).symm
    by_cases hv : t v = s v
    · left
      funext w
      by_cases hw : w = v
      · rw [hw, hv]
      · exact h' w hw
    · right
      funext w
      by_cases hw : w = v
      · subst hw
        cases h1 : t w <;> cases h2 : s w <;> simp_all [flipAt]
      · simp [flipAt, hw, h' w hw]
  · rintro (rfl | rfl) w hw
    · rfl
    · have : w ≠ v := fun h => hw ⟨(), h.symm⟩
      simp [flipAt, this]

omit [Fintype V] in
theorem spin_apply_of_agree (a : Axis) (v : V) {s t : V → Bool} (h : t = s ∨ t = flipAt [v] s) :
    spin a v s t = spinMatrix a (s v) (t v) :=
  embed_apply_of (fun _ : Unit => v)
    ((fun s t => spinMatrix a (s ()) (t ()) : (Unit → Bool) → (Unit → Bool) → ℂ) : Op Unit)
    ((agree_iff v s t).mpr h)

omit [Fintype V] in
theorem spin_apply_of_not_agree (a : Axis) (v : V) {s t : V → Bool}
    (h : ¬ (t = s ∨ t = flipAt [v] s)) : spin a v s t = 0 :=
  embed_apply_of_not (fun _ : Unit => v)
    ((fun s t => spinMatrix a (s ()) (t ()) : (Unit → Bool) → (Unit → Bool) → ℂ) : Op Unit)
    fun h' => h ((agree_iff v s t).mp h')

omit [Fintype V] in
/-- The flip of one spin changes the configuration. -/
theorem flipAt_singleton_ne (v : V) (s : V → Bool) : s ≠ flipAt [v] s := by
  intro h
  have := congrFun h v
  simp [flipAt] at this

/-- The entries of `Sᶻ`. -/
theorem spin_Z_apply (v : V) (s t : V → Bool) :
    spin .Z v s t = if t = s then (if s v then -1 / 2 else 1 / 2) else 0 := by
  by_cases h1 : t = s
  · subst h1
    rw [spin_apply_of_agree _ _ (Or.inl rfl)]
    simp [spinMatrix]
  · by_cases h2 : t = flipAt [v] s
    · rw [spin_apply_of_agree _ _ (Or.inr h2)]
      have : s v ≠ t v := by rw [h2]; simp [flipAt]
      simp [spinMatrix, this, h1]
    · rw [spin_apply_of_not_agree _ _ fun h => h.elim h1 h2]
      simp [h1]

/-- The entries of `Sˣ`. -/
theorem spin_X_apply (v : V) (s t : V → Bool) :
    spin .X v s t = if t = flipAt [v] s then 1 / 2 else 0 := by
  by_cases h2 : t = flipAt [v] s
  · rw [spin_apply_of_agree _ _ (Or.inr h2)]
    have : s v ≠ t v := by rw [h2]; simp [flipAt]
    rw [ite_eq_left h2]
    simp [spinMatrix, this]
  · by_cases h1 : t = s
    · subst h1
      rw [spin_apply_of_agree _ _ (Or.inl rfl)]
      simp [spinMatrix, flipAt_singleton_ne]
    · rw [spin_apply_of_not_agree _ _ fun h => h.elim h1 h2]
      simp [h2]

/-- The entries of `Sʸ`. -/
theorem spin_Y_apply (v : V) (s t : V → Bool) :
    spin .Y v s t
      = if t = flipAt [v] s then (if s v then Complex.I / 2 else -Complex.I / 2) else 0 := by
  by_cases h2 : t = flipAt [v] s
  · rw [spin_apply_of_agree _ _ (Or.inr h2)]
    have : s v ≠ t v := by rw [h2]; simp [flipAt]
    rw [ite_eq_left h2]
    simp [spinMatrix, this]
  · by_cases h1 : t = s
    · subst h1
      rw [spin_apply_of_agree _ _ (Or.inl rfl)]
      simp [spinMatrix, flipAt_singleton_ne]
    · rw [spin_apply_of_not_agree _ _ fun h => h.elim h1 h2]
      simp [h2]

theorem LocalTerm.op_apply (t : LocalTerm V) (s s' : V → Bool) :
    t.op s s' = ((t.matrix s s' : ℤ) : ℂ) := rfl

/-- The product of the signs over a list of sites is the product of the operators `2 Sᶻ`. -/
theorem LocalTerm.op_signs (S : List V) :
    (LocalTerm.signs S).op = (S.map fun v => (2 : ℂ) • spin .Z v).prod := by
  induction S with
  | nil =>
    ext s t
    simp only [LocalTerm.op_apply, LocalTerm.matrix, spinSign, List.map_nil, List.prod_nil,
      Matrix.one_apply, eq_comm (a := t)]
    split_ifs <;> simp
  | cons v S ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    ext s t
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · simp only [Matrix.smul_apply, spin_Z_apply, LocalTerm.op_apply, LocalTerm.matrix, spinSign,
        List.map_cons, List.prod_cons, smul_eq_mul]
      by_cases hts : t = s <;> cases hv : s v <;> simp [hts] <;> ring
    · intro u _ hu
      rw [Matrix.smul_apply, spin_Z_apply, ite_eq_right hu, smul_zero,
        zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h

/-- The exchange of two opposite spins is twice `X_a X_b + Y_a Y_b`. -/
theorem LocalTerm.op_swap_nil {a b : V} (hab : a ≠ b) :
    (LocalTerm.swap a b []).op
      = (2 : ℂ) • (spin .X a * spin .X b + spin .Y a * spin .Y b) := by
  have hflip : ∀ s : V → Bool, flipAt [b] (flipAt [a] s) = flipAt [a, b] s := by
    intro s
    funext v
    by_cases hva : v = a
    · subst hva; simp [flipAt, hab]
    · by_cases hvb : v = b
      · subst hvb; simp [flipAt, hva]
      · simp [flipAt, hva, hvb]
  have hb : ∀ s : V → Bool, flipAt [a] s b = s b := fun s => by simp [flipAt, hab.symm]
  ext s t
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (flipAt [a] s), Finset.sum_eq_single (flipAt [a] s)]
  · simp only [spin_X_apply, spin_Y_apply, ite_true, hflip, hb, LocalTerm.op_apply,
      LocalTerm.matrix, spinSign, List.map_nil, List.prod_nil, smul_eq_mul]
    by_cases ht : t = flipAt [a, b] s
    · have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      cases ha : s a <;> cases hb' : s b <;> simp [ht] <;> ring_nf <;>
        simp [Complex.I_sq] <;> norm_num
    · simp [ht]
  · intro u _ hu
    rw [spin_Y_apply, ite_eq_right hu, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    rw [spin_X_apply, ite_eq_right hu, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- An exchange with signs is the product of the exchange and the signs. -/
theorem LocalTerm.op_swap {a b : V} (hab : a ≠ b) {S : List V} (ha : a ∉ S) (hb : b ∉ S) :
    (LocalTerm.swap a b S).op
      = ((2 : ℂ) • (spin .X a * spin .X b + spin .Y a * spin .Y b))
        * (S.map fun v => (2 : ℂ) • spin .Z v).prod := by
  rw [← LocalTerm.op_swap_nil hab, ← LocalTerm.op_signs]
  have hdisj : ∀ v ∈ S, v ∉ [a, b] := by
    intro v hv hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ha hv
    · exact hb hv
  ext s t
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipAt [a, b] s)]
  · simp only [LocalTerm.op_apply, LocalTerm.matrix, spinSign_flipAt hdisj]
    by_cases h1 : s a = s b <;> by_cases h2 : t = flipAt [a, b] s <;> simp [h1, h2, spinSign]
  · intro u _ hu
    rw [LocalTerm.op_apply]
    simp [LocalTerm.matrix, hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The embedding of a local term along an injective map of sites. -/
theorem LocalTerm.embed_op [Fintype W] [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (t : LocalTerm V) : embed f t.op = (t.map f).op := by
  classical
  -- two configurations that agree outside the image, and are related by a flip on the image
  have key : ∀ (S : List V) (s t : W → Bool),
      ((∀ w, w ∉ Set.range f → s w = t w) ∧ t ∘ f = flipAt S (s ∘ f)) ↔ t = flipAt (S.map f) s := by
    intro S s t
    constructor
    · rintro ⟨h1, h2⟩
      funext w
      by_cases hw : w ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hw
        have h3 := congrFun h2 v
        simpa [flipAt, hf.eq_iff] using h3
      · have h3 : w ∉ S.map f := fun h => hw (by
          obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
          exact ⟨v, rfl⟩)
        rw [flipAt, ite_eq_right h3, h1 w hw]
    · rintro rfl
      refine ⟨fun w hw => ?_, ?_⟩
      · have h3 : w ∉ S.map f := fun h => hw (by
          obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
          exact ⟨v, rfl⟩)
        rw [flipAt, ite_eq_right h3]
      · funext v
        simp [flipAt, hf.eq_iff]
  have hsign : ∀ (S : List V) (s : W → Bool), spinSign (S.map f) s = spinSign S (s ∘ f) := by
    intro S s
    simp [spinSign, List.map_map, Function.comp_def]
  have hid : ∀ (s : V → Bool), flipAt ([] : List V) s = s := fun s => by
    funext v; simp [flipAt]
  have hid' : ∀ (s : W → Bool), flipAt ([] : List W) s = s := fun s => by
    funext v; simp [flipAt]
  ext s t'
  rw [embed_apply]
  cases t with
  | signs S =>
    have h0 := key [] s t'
    simp only [List.map_nil, hid, hid'] at h0
    simp only [LocalTerm.map, LocalTerm.op_apply, LocalTerm.matrix, hsign, ← h0]
    by_cases h1 : ∀ w, w ∉ Set.range f → s w = t' w
    · simp only [eq_true h1, true_and, ite_true]
    · simp only [eq_false h1, false_and, and_false, ite_false, Int.cast_zero]
  | swap a b S =>
    have h0 := key [a, b] s t'
    simp only [List.map_cons, List.map_nil] at h0
    simp only [LocalTerm.map, LocalTerm.op_apply, LocalTerm.matrix, hsign, ← h0,
      Function.comp_apply]
    by_cases h1 : ∀ w, w ∉ Set.range f → s w = t' w
    · simp only [eq_true h1, true_and, ite_true]
    · simp only [eq_false h1, false_and, and_false, ite_false, Int.cast_zero]
  | pair a b c d =>
    have h0 := key [a, b, c, d] s t'
    simp only [List.map_cons, List.map_nil] at h0
    simp only [LocalTerm.map, LocalTerm.op_apply, LocalTerm.matrix, ← h0, Function.comp_apply]
    by_cases h1 : ∀ w, w ∉ Set.range f → s w = t' w
    · simp only [eq_true h1, true_and, ite_true]
    · simp only [eq_false h1, false_and, and_false, ite_false, Int.cast_zero]

end Spins

/-- The matrices in the commutators are four times the Hamiltonian of the twelve bonds. -/
theorem hamiltonian_eq (Δ : ℝ) :
    hopMatrix.map (Int.cast : ℤ → ℂ) + (Δ : ℂ) • parityMatrix.map (Int.cast : ℤ → ℂ)
      = (4 : ℂ) • (clusterBonds.map fun p => bondTerm Δ p.1 p.2).sum := by
  have key : ∀ L : List (Fin 12 × Fin 12), (∀ p ∈ L, p.1 ≠ p.2) →
      (L.map fun p => 2 • (LocalTerm.swap p.1 p.2 []).matrix).sum.map (Int.cast : ℤ → ℂ)
        + (Δ : ℂ) • (L.map fun p => (LocalTerm.signs [p.1, p.2]).matrix).sum.map (Int.cast : ℤ → ℂ)
      = (4 : ℂ) • (L.map fun p => bondTerm Δ p.1 p.2).sum := by
    intro L
    induction L with
    | nil => intro _; ext s t; simp
    | cons p L ih =>
      intro h
      have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      have h2 : (LocalTerm.swap p.1 p.2 []).matrix.map (Int.cast : ℤ → ℂ)
          = (2 : ℂ) • (spin .X p.1 * spin .X p.2 + spin .Y p.1 * spin .Y p.2) :=
        LocalTerm.op_swap_nil (h p List.mem_cons_self)
      have h3 : (LocalTerm.signs [p.1, p.2]).matrix.map (Int.cast : ℤ → ℂ)
          = (4 : ℂ) • (spin .Z p.1 * spin .Z p.2) := by
        refine (LocalTerm.op_signs [p.1, p.2]).trans ?_
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          smul_mul_smul_comm]
        norm_num
      have h4 : (2 • (LocalTerm.swap p.1 p.2 []).matrix).map (Int.cast : ℤ → ℂ)
          = (2 : ℂ) • (LocalTerm.swap p.1 p.2 []).matrix.map (Int.cast : ℤ → ℂ) := by
        ext s t
        rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, map_apply]
        simp
      have h5 : ∀ A B : Matrix ClusterConf ClusterConf ℤ,
          (A + B).map (Int.cast : ℤ → ℂ) = A.map Int.cast + B.map Int.cast := fun A B => by
        ext s t; simp
      simp only [List.map_cons, List.sum_cons]
      rw [h5, h5, h4, h2, h3, smul_add (4 : ℂ), ← h1, bondTerm]
      module
  exact key clusterBonds fun p hp => mem_shellPairs_ne hp

/-- A real positive definite matrix is positive definite over the complex numbers. -/
theorem posDef_complex {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    (M.map (Complex.ofReal : ℝ → ℂ)).PosDef := by
  have hsymm : ∀ i j, M i j = M j i := fun i j => by
    have := hM.isHermitian.apply j i
    simpa using this
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    rw [conjTranspose_apply, map_apply, map_apply, hsymm j i, Complex.star_def, Complex.conj_ofReal]
  -- the form is the sum of the forms of the real and the imaginary part
  set a : n → ℝ := fun i => (x i).re with ha
  set b : n → ℝ := fun i => (x i).im with hb
  have hx' : ∀ i, x i = (a i : ℂ) + (b i : ℂ) * Complex.I := fun i => (Complex.re_add_im (x i)).symm
  have hform : star x ⬝ᵥ M.map (Complex.ofReal : ℝ → ℂ) *ᵥ x
      = ((∑ i, ∑ j, a i * M i j * a j + ∑ i, ∑ j, b i * M i j * b j : ℝ) : ℂ) := by
    have hcross : ∑ i, ∑ j, a i * M i j * b j = ∑ i, ∑ j, b i * M i j * a j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm j i]; ring
    have hexpand : star x ⬝ᵥ M.map (Complex.ofReal : ℝ → ℂ) *ᵥ x
        = ((∑ i, ∑ j, a i * M i j * a j + ∑ i, ∑ j, b i * M i j * b j : ℝ) : ℂ)
          + ((∑ i, ∑ j, a i * M i j * b j - ∑ i, ∑ j, b i * M i j * a j : ℝ) : ℂ) * Complex.I := by
      simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Finset.mul_sum]
      push_cast
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx' i, hx' j, Complex.star_def]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (-(b i : ℂ) * M i j * b j) * Complex.I_mul_I
    rw [hexpand, hcross, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
  rw [hform]
  have hnonneg : ∀ y : n → ℝ, 0 ≤ ∑ i, ∑ j, y i * M i j * y j := fun y => by
    by_cases hy : y = 0
    · simp [hy]
    · exact (sum_pos_of_posDef hM hy).le
  have hpos : 0 < ∑ i, ∑ j, a i * M i j * a j + ∑ i, ∑ j, b i * M i j * b j := by
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := fun hb0 => hx (by
        funext i
        rw [hx' i, congrFun ha0 i, congrFun hb0 i]; simp)
      linarith [hnonneg a, sum_pos_of_posDef hM hb0]
    · linarith [hnonneg b, sum_pos_of_posDef hM ha0]
  exact_mod_cast hpos

end HoneycombXXZ
