-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.LocalFacts

/-!
# States of the infinite lattice from compatible families, and product states

A trial state of the infinite lattice is built in two steps: a product of density matrices on
disjoint finite sets of sites that cover the lattice, and layers of unitary gates with disjoint
finite supports. This file has the first step.
-/

@[expose] public section

open scoped Matrix ComplexOrder

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- Compatible positive normalized functionals on the matrix algebras of all finite sets of sites
define a state. -/
theorem exists_state_of_family (φ : ∀ X : Finset Site, Op X →ₗ[ℂ] ℂ)
    (hcompat : ∀ {X Y : Finset Site} (h : X ≤ Y) (A : Op X), φ Y (inclusion h A) = φ X A)
    (hone : ∀ X, φ X 1 = 1) (hpos : ∀ X A, 0 ≤ φ X (star A * A)) :
    ∃ ω : State, ∀ (X : Finset Site) (A : Op X), ω (ofLocal X A) = φ X A := by
  have hwd : ∀ {X Y : Finset Site} {M : Op X} {N : Op Y},
      ofLocal X M = ofLocal Y N → φ X M = φ Y N := by
    intro X Y M N h
    have hZ : inclusion (le_sup_left : X ≤ X ⊔ Y) M =
        inclusion (le_sup_right : Y ≤ X ⊔ Y) N := by
      apply ofLocal_injective (X ⊔ Y)
      rw [ofLocal_inclusion, ofLocal_inclusion, h]
    rw [← hcompat (le_sup_left : X ≤ X ⊔ Y) M, ← hcompat (le_sup_right : Y ≤ X ⊔ Y) N, hZ]
  let f : LocalAlgebra → ℂ := fun A =>
    φ (exists_ofLocal A).choose (exists_ofLocal A).choose_spec.choose
  have hf : ∀ (X : Finset Site) (M : Op X), f (ofLocal X M) = φ X M := by
    intro X M
    exact hwd (exists_ofLocal (ofLocal X M)).choose_spec.choose_spec.symm
  refine ⟨{
    toLinearMap := {
      toFun := f
      map_add' := fun A B => by
        obtain ⟨X, M, N, rfl, rfl⟩ := exists_ofLocal₂ A B
        rw [← map_add (ofLocal X), hf, hf, hf, map_add]
      map_smul' := fun c A => by
        obtain ⟨X, M, rfl⟩ := exists_ofLocal A
        have hsmul : ofLocal X (c • M) = c • ofLocal X M := map_smul (ofLocal X) c M
        rw [← hsmul, hf, hf, map_smul, RingHom.id_apply]
    }
    map_one := by
      change f 1 = 1
      rw [← _root_.map_one (ofLocal ∅), hf, hone]
    nonneg := fun A => by
      change 0 ≤ f (star A * A)
      obtain ⟨X, M, rfl⟩ := exists_ofLocal A
      rw [← map_star (ofLocal X), ← map_mul (ofLocal X), hf]
      exact hpos X M
  }, hf⟩

/-- A state composed with a homomorphism of star algebras. -/
def State.comp (ω : State) (T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra) : State where
  toLinearMap := ω.toLinearMap ∘ₗ T.toAlgHom.toLinearMap
  map_one := by
    change ω (T 1) = 1
    rw [show T 1 = 1 from _root_.map_one T]
    exact ω.map_one
  nonneg A := by
    change 0 ≤ ω (T (star A * A))
    rw [show T (star A * A) = star (T A) * T A by rw [map_mul, map_star]]
    exact ω.nonneg (T A)

theorem State.comp_apply (ω : State) (T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra) (A : LocalAlgebra) :
    ω.comp T A = ω (T A) := rfl

private lemma inclusion_refl {X : Finset Site} (h : X ≤ X) (A : Op X) :
    inclusion h A = A := by
  rw [inclusion, embedHom_apply]
  exact embed_id A

private lemma inclusion_trans {X Y Z : Finset Site} (hXY : X ≤ Y) (hYZ : Y ≤ Z) (A : Op X) :
    inclusion (hXY.trans hYZ) A = inclusion hYZ (inclusion hXY A) := by
  simp only [inclusion, embedHom_apply, embed_embed (includeSites hYZ).injective]
  rfl

private lemma biUnion_mono {ι : Type*} (supp : ι → Finset Site) {I J : Finset ι} (hIJ : I ⊆ J) :
    I.biUnion supp ≤ J.biUnion supp := by
  intro u hu
  rw [Finset.mem_biUnion] at hu ⊢
  obtain ⟨i, hi, hui⟩ := hu
  exact ⟨i, hIJ hi, hui⟩

private lemma subset_biUnion {ι : Type*} (supp : ι → Finset Site) {I : Finset ι} {i : ι}
    (hi : i ∈ I) : supp i ≤ I.biUnion supp := by
  intro u hu
  rw [Finset.mem_biUnion]
  exact ⟨i, hi, hu⟩

private lemma sum_re_eq {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma sum_im_eq {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).im = ∑ a ∈ s, (f a).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma sum_star_mul_self_nonneg {α : Type*} (s : Finset α) (g : α → ℂ) :
    (0 : ℂ) ≤ ∑ a ∈ s, star (g a) * g a := by
  rw [RCLike.nonneg_iff]
  change 0 ≤ (∑ a ∈ s, star (g a) * g a).re ∧ (∑ a ∈ s, star (g a) * g a).im = 0
  simp only [sum_re_eq, sum_im_eq, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  refine ⟨Finset.sum_nonneg fun a _ => by nlinarith [sq_nonneg (g a).re, sq_nonneg (g a).im], ?_⟩
  exact Finset.sum_eq_zero fun a _ => by ring

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (x : n → ℂ) :
    (0 : ℂ) ≤ ∑ i : n, ∑ j : n, star (x i) * M i j * x j := by
  classical
  let xf : n →₀ ℂ := {
    support := Finset.univ.filter fun i => x i ≠ 0
    toFun := x
    mem_support_toFun := fun i => by simp
  }
  have h := hM.2 xf
  have heq : (xf.sum fun i xi => xf.sum fun j xj => star xi * M i j * xj) =
      ∑ i : n, ∑ j : n, star (x i) * M i j * x j := by
    change (∑ i ∈ xf.support, ∑ j ∈ xf.support, star (x i) * M i j * x j) = _
    have hinner : ∀ i : n,
        (∑ j ∈ xf.support, star (x i) * M i j * x j) =
        ∑ j : n, star (x i) * M i j * x j := by
      intro i
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hxj : x j = 0 := by
        by_contra hne
        exact hj ((xf.mem_support_toFun j).mpr hne)
      simp [hxj]
    simp_rw [hinner]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hxi : x i = 0 := by
      by_contra hne
      exact hi ((xf.mem_support_toFun i).mpr hne)
    simp [hxi]
  rwa [heq] at h

private lemma sum_eq_add_of_support_pair {n : Type*} [Fintype n] [DecidableEq n]
    {a j : n} (hja : j ≠ a) (f : n → ℂ) (hf : ∀ i, i ≠ a → i ≠ j → f i = 0) :
    ∑ i : n, f i = f a + f j := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, j} : Finset n))]
  · rw [Finset.sum_pair (Ne.symm hja)]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hf i hi.1 hi.2

private lemma posSemidef_cholesky_aux {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ (s : Finset n) (M : Matrix n n ℂ),
      M.IsHermitian →
      (∀ x : n → ℂ, (0 : ℂ) ≤ ∑ i : n, ∑ j : n, star (x i) * M i j * x j) →
      (∀ i j, (i ∉ s ∨ j ∉ s) → M i j = 0) →
      ∃ C : Matrix n n ℂ, (∀ k j, k ∉ s → C k j = 0) ∧ M = Cᴴ * C := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M _ _ hsupp
    refine ⟨0, fun _ _ _ => rfl, ?_⟩
    ext i j
    simp [hsupp i j (Or.inl (by simp))]
  | insert a s ha ih =>
    intro M hH hpsd hsupp
    have hH_apply : ∀ i j, star (M j i) = M i j := fun i j => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j
    have hMaa_nonneg : (0 : ℂ) ≤ M a a := by
      have h := hpsd (fun i => if i = a then (1 : ℂ) else 0)
      have hsum : (∑ i : n, ∑ j : n,
          star (if i = a then (1 : ℂ) else 0) * M i j *
            (if j = a then (1 : ℂ) else 0)) = M a a := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro j _ hja; simp [hja]
          · intro h; exact (h (Finset.mem_univ a)).elim
        · intro i _ hia
          exact Finset.sum_eq_zero fun j _ => by simp [hia]
        · intro h; exact (h (Finset.mem_univ a)).elim
      rwa [hsum] at h
    have hMaa_re : 0 ≤ (M a a).re := (RCLike.nonneg_iff.mp hMaa_nonneg).1
    have hMaa_im : (M a a).im = 0 := (RCLike.nonneg_iff.mp hMaa_nonneg).2
    have hMaa_eq : M a a = ((M a a).re : ℂ) :=
      Complex.ext (by simp) (by simpa using hMaa_im)
    by_cases hzero : (M a a).re = 0
    · have hMaa0 : M a a = 0 := by
        rw [hMaa_eq, hzero, Complex.ofReal_zero]
      have hrow0 : ∀ j : n, M a j = 0 := by
        intro j
        by_cases hja : j = a
        · subst hja; exact hMaa0
        · set c : ℂ := M a j
          have hMaj : M a j = c := rfl
          have hMja : M j a = star c := (hH_apply j a).symm
          set r : ℝ := c.re ^ 2 + c.im ^ 2
          have hr_nonneg : 0 ≤ r := by nlinarith [sq_nonneg c.re, sq_nonneg c.im]
          have hr0 : r = 0 := by
            by_contra hr_ne
            have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
            let t : ℝ := ((M j j).re + 1) / (2 * r)
            let x : n → ℂ := fun i => if i = a then -((t : ℂ) * c) else if i = j then 1 else 0
            have hxa : x a = -((t : ℂ) * c) := by simp [x]
            have hxj : x j = 1 := by simp [x, hja]
            have hQ : (∑ i : n, ∑ l : n, star (x i) * M i l * x l) =
                M j j - 2 * (t : ℂ) * (star c * c) := by
              have hQ1 : (∑ i : n, ∑ l : n, star (x i) * M i l * x l) =
                  (star (x a) * M a a * x a + star (x a) * M a j * x j) +
                  (star (x j) * M j a * x a + star (x j) * M j j * x j) := by
                rw [sum_eq_add_of_support_pair hja]
                · congr 1
                  · exact sum_eq_add_of_support_pair hja _ fun l hla hlj => by simp [x, hla, hlj]
                  · exact sum_eq_add_of_support_pair hja _ fun l hla hlj => by simp [x, hla, hlj]
                · intro i hia hij
                  exact Finset.sum_eq_zero fun l _ => by simp [x, hia, hij]
              rw [hQ1, hxa, hxj, hMaa0, hMaj, hMja]
              have hstar_t : star (t : ℂ) = (t : ℂ) := by
                rw [Complex.star_def, Complex.conj_ofReal]
              simp only [star_neg, star_mul, hstar_t, star_one]
              ring
            have hQ_re : 0 ≤ (M j j - 2 * (t : ℂ) * (star c * c)).re := by
              have h := hpsd x
              rw [hQ] at h
              exact (RCLike.nonneg_iff.mp h).1
            have hcc : star c * c = (r : ℂ) := by
              apply Complex.ext
              · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
                  Complex.ofReal_re, r]
                ring
              · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
                  Complex.ofReal_im]
                ring
            have hre_val : (M j j - 2 * (t : ℂ) * (star c * c)).re = (M j j).re - 2 * t * r := by
              have h2tr : 2 * (t : ℂ) * (star c * c) = ((2 * t * r : ℝ) : ℂ) := by
                rw [hcc]
                push_cast
                ring
              rw [h2tr, Complex.sub_re, Complex.ofReal_re]
            rw [hre_val] at hQ_re
            have htr : 2 * t * r = (M j j).re + 1 := by
              dsimp only [t]
              have h2r : 2 * r ≠ 0 := by linarith
              calc 2 * (((M j j).re + 1) / (2 * r)) * r
                  = ((M j j).re + 1) * (2 * r) / (2 * r) := by ring
                _ = (M j j).re + 1 := mul_div_cancel_right₀ _ h2r
            linarith
          have hcre : c.re = 0 := by nlinarith [sq_nonneg c.re, sq_nonneg c.im]
          have hcim : c.im = 0 := by nlinarith [sq_nonneg c.re, sq_nonneg c.im]
          exact Complex.ext (by simpa using hcre) (by simpa using hcim)
      have hcol0 : ∀ i : n, M i a = 0 := fun i => by
        rw [← hH_apply i a, hrow0 i, star_zero]
      have hsupp' : ∀ i j, (i ∉ s ∨ j ∉ s) → M i j = 0 := by
        rintro i j (hi | hj)
        · by_cases hia : i = a
          · subst hia; exact hrow0 j
          · exact hsupp i j (Or.inl (by simp [hia, hi]))
        · by_cases hja : j = a
          · subst hja; exact hcol0 i
          · exact hsupp i j (Or.inr (by simp [hja, hj]))
      obtain ⟨C, hC_zero, hC_eq⟩ := ih M hH hpsd hsupp'
      exact ⟨C, fun k j hk => hC_zero k j (fun h => hk (Finset.mem_insert_of_mem h)), hC_eq⟩
    · have hd_pos : 0 < (M a a).re := lt_of_le_of_ne hMaa_re (Ne.symm hzero)
      set r : ℝ := Real.sqrt (M a a).re
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_sq : r * r = (M a a).re := Real.mul_self_sqrt hMaa_re
      have hr_sq_c : (r : ℂ) * (r : ℂ) = M a a := by
        rw [← Complex.ofReal_mul, hr_sq, ← hMaa_eq]
      have hr_inv_mul : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr_ne, Complex.ofReal_one]
      have hr_mul_inv : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
        rw [mul_comm, hr_inv_mul]
      have hstar_r : star (r : ℂ) = (r : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hstar_rinv : star ((r⁻¹ : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hstar_mul : ∀ a b : ℂ, star (a * b) = star b * star a := by
        intro a b; rw [star_mul]
      let w : n → ℂ := fun j => ((r⁻¹ : ℝ) : ℂ) * M a j
      have hMaj : ∀ j, M a j = (r : ℂ) * w j := fun j => by
        dsimp only [w]
        rw [← mul_assoc, hr_mul_inv, one_mul]
      have hMia : ∀ i, M i a = (r : ℂ) * star (w i) := by
        intro i
        rw [← hH_apply i a, hMaj i, star_mul, hstar_r, mul_comm]
      have hwa : w a = (r : ℂ) := by
        dsimp only [w]
        rw [← hr_sq_c, ← mul_assoc, hr_inv_mul, one_mul]
      have hw_zero : ∀ j, j ∉ insert a s → w j = 0 := fun j hj => by
        dsimp only [w]
        rw [hsupp a j (Or.inr hj), mul_zero]
      let M' : Matrix n n ℂ := fun i j => M i j - star (w i) * w j
      have hH' : M'.IsHermitian := by
        ext i j
        rw [Matrix.conjTranspose_apply]
        dsimp only [M']
        rw [star_sub, hstar_mul (star (w j)) (w i), star_star, hH_apply]
      have hM'a : ∀ j, M' a j = 0 := by
        intro j
        dsimp only [M']
        rw [hwa, hstar_r, ← hMaj j, sub_self]
      have hM'a' : ∀ i, M' i a = 0 := by
        intro i
        have h := congrFun (congrFun hH' i) a
        rw [Matrix.conjTranspose_apply, hM'a i, star_zero] at h
        exact h.symm
      have hsupp' : ∀ i j, (i ∉ s ∨ j ∉ s) → M' i j = 0 := by
        rintro i j (hi | hj)
        · by_cases hia : i = a
          · subst hia; exact hM'a j
          · have hi' : i ∉ insert a s := by simp [hia, hi]
            dsimp only [M']
            rw [hsupp i j (Or.inl hi'), hw_zero i hi', star_zero, zero_mul, sub_zero]
        · by_cases hja : j = a
          · subst hja; exact hM'a' i
          · have hj' : j ∉ insert a s := by simp [hja, hj]
            dsimp only [M']
            rw [hsupp i j (Or.inr hj'), hw_zero j hj', mul_zero, sub_zero]
      have hpsd' : ∀ x : n → ℂ, (0 : ℂ) ≤ ∑ i : n, ∑ j : n, star (x i) * M' i j * x j := by
        intro x
        let S : ℂ := ∑ j : n, w j * x j
        let α : ℂ := -(((r⁻¹ : ℝ) : ℂ) * S)
        let u : n → ℂ := fun i => if i = a then α else 0
        let y : n → ℂ := fun i => x i + u i
        have hα1 : star α * (r : ℂ) = -star S := by
          dsimp only [α]
          rw [star_neg, star_mul, hstar_rinv]
          calc -(star S * ((r⁻¹ : ℝ) : ℂ)) * (r : ℂ)
              = -(star S * (((r⁻¹ : ℝ) : ℂ) * (r : ℂ))) := by ring
            _ = -star S := by rw [hr_inv_mul, mul_one]
        have hα2 : (r : ℂ) * α = -S := by
          dsimp only [α]
          calc (r : ℂ) * -(((r⁻¹ : ℝ) : ℂ) * S)
              = -(((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * S) := by ring
            _ = -S := by rw [hr_mul_inv, one_mul]
        have hsum2 : (∑ i : n, ∑ j : n, star (u i) * M i j * x j) = -(star S * S) := by
          rw [Finset.sum_eq_single a]
          · have hu : u a = α := if_pos rfl
            simp_rw [hu, hMaj]
            have hterm : ∀ j : n, star α * ((r : ℂ) * w j) * x j =
                (star α * (r : ℂ)) * (w j * x j) := fun j => by ring
            simp_rw [hterm, ← Finset.mul_sum, hα1]
            change -star S * S = -(star S * S)
            ring
          · intro i _ hia
            exact Finset.sum_eq_zero fun j _ => by simp [u, hia]
          · intro h; exact (h (Finset.mem_univ a)).elim
        have hsum3 : (∑ i : n, ∑ j : n, star (x i) * M i j * u j) = -(star S * S) := by
          have hinner : ∀ i : n,
              (∑ j : n, star (x i) * M i j * u j) = star (w i * x i) * ((r : ℂ) * α) := by
            intro i
            rw [Finset.sum_eq_single a]
            · have hu : u a = α := if_pos rfl
              rw [hu, hMia i, hstar_mul (w i) (x i)]
              ring
            · intro j _ hja; simp [u, hja]
            · intro h; exact (h (Finset.mem_univ a)).elim
          simp_rw [hinner, ← Finset.sum_mul, ← star_sum, hα2]
          change star S * -S = -(star S * S)
          ring
        have hsum4 : (∑ i : n, ∑ j : n, star (u i) * M i j * u j) = star S * S := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · have hu : u a = α := if_pos rfl
              rw [hu, ← hr_sq_c]
              calc star α * ((r : ℂ) * (r : ℂ)) * α
                  = (star α * (r : ℂ)) * ((r : ℂ) * α) := by ring
                _ = (-star S) * (-S) := by rw [hα1, hα2]
                _ = star S * S := by ring
            · intro j _ hja; simp [u, hja]
            · intro h; exact (h (Finset.mem_univ a)).elim
          · intro i _ hia
            exact Finset.sum_eq_zero fun j _ => by simp [u, hia]
          · intro h; exact (h (Finset.mem_univ a)).elim
        have hsum_w : (∑ i : n, ∑ j : n, star (x i) * (star (w i) * w j) * x j) = star S * S := by
          have hterm : ∀ i j : n,
              star (x i) * (star (w i) * w j) * x j = star (w i * x i) * (w j * x j) := by
            intro i j; rw [hstar_mul (w i) (x i)]; ring
          simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
          rfl
        have hy_expand : (∑ i : n, ∑ j : n, star (y i) * M i j * y j) =
            (∑ i : n, ∑ j : n, star (x i) * M i j * x j) +
            (∑ i : n, ∑ j : n, star (u i) * M i j * x j) +
            (∑ i : n, ∑ j : n, star (x i) * M i j * u j) +
            (∑ i : n, ∑ j : n, star (u i) * M i j * u j) := by
          have hpt : ∀ i j : n,
              star (y i) * M i j * y j =
              ((star (x i) * M i j * x j + star (u i) * M i j * x j) +
                star (x i) * M i j * u j) + star (u i) * M i j * u j := by
            intro i j
            dsimp only [y]
            rw [star_add]
            ring
          simp_rw [hpt, Finset.sum_add_distrib]
        have hM'_expand : (∑ i : n, ∑ j : n, star (x i) * M' i j * x j) =
            (∑ i : n, ∑ j : n, star (x i) * M i j * x j) -
            (∑ i : n, ∑ j : n, star (x i) * (star (w i) * w j) * x j) := by
          have hpt : ∀ i j : n,
              star (x i) * M' i j * x j =
              star (x i) * M i j * x j - star (x i) * (star (w i) * w j) * x j := by
            intro i j; dsimp only [M']; ring
          simp_rw [hpt, Finset.sum_sub_distrib]
        have heq : (∑ i : n, ∑ j : n, star (x i) * M' i j * x j) =
            ∑ i : n, ∑ j : n, star (y i) * M i j * y j := by
          rw [hM'_expand, hy_expand, hsum2, hsum3, hsum4, hsum_w]
          ring
        rw [heq]
        exact hpsd y
      obtain ⟨C', hC'_zero, hC'_eq⟩ := ih M' hH' hpsd' hsupp'
      let C : Matrix n n ℂ := fun k j => if k = a then w j else C' k j
      refine ⟨C, ?_, ?_⟩
      · intro k j hk
        have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a s)
        have hks : k ∉ s := fun h => hk (Finset.mem_insert_of_mem h)
        dsimp only [C]
        rw [if_neg hka]
        exact hC'_zero k j hks
      · ext i j
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        have hLHS : (∑ k : n, star (C k i) * C k j) =
            star (w i) * w j + ∑ k ∈ Finset.univ.erase a, star (C' k i) * C' k j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          congr 1
          · simp [C]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hka : k ≠ a := (Finset.mem_erase.mp hk).1
            simp [C, hka]
        have hRHS : M' i j = ∑ k ∈ Finset.univ.erase a, star (C' k i) * C' k j := by
          have h := congrFun (congrFun hC'_eq i) j
          rw [Matrix.mul_apply] at h
          simp_rw [Matrix.conjTranspose_apply] at h
          rw [h, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          rw [hC'_zero a i ha, star_zero, zero_mul, zero_add]
        rw [hLHS, ← hRHS]
        dsimp only [M']
        ring

private lemma posSemidef_eq_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : ∃ C : Matrix n n ℂ, M = Cᴴ * C := by
  obtain ⟨C, -, hC⟩ := posSemidef_cholesky_aux Finset.univ M hM.1
    (posSemidef_quad_nonneg hM) (fun i j h => by simp at h)
  exact ⟨C, hC⟩

/-- The product density matrix on `I.biUnion supp`. -/
private def prodRho {ι : Type*} (supp : ι → Finset Site) (ρ : ∀ i, Op (supp i))
    (I : Finset ι) : Op (I.biUnion supp) :=
  fun s t => ∏ i : I,
    ρ i (fun v => s (includeSites (subset_biUnion supp i.2) v))
      (fun v => t (includeSites (subset_biUnion supp i.2) v))

private lemma prodRho_star_mul_nonneg {ι : Type*} (supp : ι → Finset Site)
    (ρ : ∀ i, Op (supp i)) (hρ : ∀ i, (ρ i).PosSemidef) (I : Finset ι)
    (B : Op (I.biUnion supp)) :
    (0 : ℂ) ≤ ∑ s : I.biUnion supp → Bool, ∑ t : I.biUnion supp → Bool,
      prodRho supp ρ I s t * (star B * B) t s := by
  classical
  let C : ∀ i, Op (supp i) := fun i => (posSemidef_eq_conjTranspose_mul_self (hρ i)).choose
  have hC : ∀ i, ρ i = (C i)ᴴ * C i :=
    fun i => (posSemidef_eq_conjTranspose_mul_self (hρ i)).choose_spec
  have hC_apply : ∀ i (a b : supp i → Bool),
      ρ i a b = ∑ k : supp i → Bool, star (C i k a) * C i k b := by
    intro i a b
    rw [hC i, Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply]
  let D : (∀ i : I, supp i → Bool) → (I.biUnion supp → Bool) → ℂ :=
    fun f s => ∏ i : I, C i (f i) (fun v => s (includeSites (subset_biUnion supp i.2) v))
  have hprod : ∀ s t : I.biUnion supp → Bool,
      prodRho supp ρ I s t = ∑ f : (∀ i : I, supp i → Bool), star (D f s) * D f t := by
    intro s t
    unfold prodRho
    simp_rw [hC_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [D, star_prod, ← Finset.prod_mul_distrib]
  let z : (∀ i : I, supp i → Bool) × (I.biUnion supp → Bool) → ℂ :=
    fun p => ∑ s : I.biUnion supp → Bool, D p.1 s * star (B p.2 s)
  have heq :
      (∑ s : I.biUnion supp → Bool, ∑ t : I.biUnion supp → Bool,
        prodRho supp ρ I s t * (star B * B) t s) =
      ∑ p : (∀ i : I, supp i → Bool) × (I.biUnion supp → Bool), star (z p) * z p := by
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (f : ∀ i : I, supp i → Bool) (u : I.biUnion supp → Bool),
        star (z (f, u)) * z (f, u) =
          ∑ s, ∑ t, (star (D f s) * D f t) * (star (B u t) * B u s) := by
      intro f u
      dsimp only [z]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [star_mul, star_star]
      ring
    simp_rw [hstep, hprod, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    trans (∑ s : I.biUnion supp → Bool, ∑ f : (∀ i : I, supp i → Bool),
        ∑ t : I.biUnion supp → Bool, ∑ u : I.biUnion supp → Bool,
          (star (D f s) * D f t) * (star (B u t) * B u s))
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    trans (∑ f : (∀ i : I, supp i → Bool), ∑ s : I.biUnion supp → Bool,
        ∑ t : I.biUnion supp → Bool, ∑ u : I.biUnion supp → Bool,
          (star (D f s) * D f t) * (star (B u t) * B u s))
    · exact Finset.sum_comm
    trans (∑ f : (∀ i : I, supp i → Bool), ∑ s : I.biUnion supp → Bool,
        ∑ u : I.biUnion supp → Bool, ∑ t : I.biUnion supp → Bool,
          (star (D f s) * D f t) * (star (B u t) * B u s))
    · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
    exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
  rw [heq]
  exact sum_star_mul_self_nonneg Finset.univ z

/-- Bijection between configurations on a disjoint union `V = U ⊔ W` and pairs of configurations. -/
private def splitConfig {U W V : Finset Site} (hU : U ≤ V) (hW : W ≤ V)
    (hdisj : Disjoint U W) (hcov : ∀ x ∈ V, x ∈ U ∨ x ∈ W) :
    (V → Bool) ≃ (U → Bool) × (W → Bool) where
  toFun s := (fun u => s (includeSites hU u), fun w => s (includeSites hW w))
  invFun p v :=
    if hv : v.1 ∈ U then p.1 ⟨v.1, hv⟩
    else p.2 ⟨v.1, (hcov v.1 v.2).resolve_left hv⟩
  left_inv s := by
    ext ⟨x, hx⟩
    dsimp only
    split_ifs with hxU
    · rfl
    · rfl
  right_inv := fun ⟨a, b⟩ => by
    apply Prod.ext
    · ext ⟨x, hx⟩
      show (if hv : x ∈ U then a ⟨x, hv⟩ else b ⟨x, (hcov x (hU hx)).resolve_left hv⟩) = a ⟨x, hx⟩
      rw [dif_pos hx]
    · ext ⟨x, hx⟩
      have hxU : x ∉ U := Finset.disjoint_right.mp hdisj hx
      show (if hv : x ∈ U then a ⟨x, hv⟩ else b ⟨x, (hcov x (hW hx)).resolve_left hv⟩) = b ⟨x, hx⟩
      rw [dif_neg hxU]

private lemma splitConfig_symm_left {U W V : Finset Site} (hU : U ≤ V) (hW : W ≤ V)
    (hdisj : Disjoint U W) (hcov : ∀ x ∈ V, x ∈ U ∨ x ∈ W)
    (a : U → Bool) (b : W → Bool) (u : U) :
    (splitConfig hU hW hdisj hcov).symm (a, b) (includeSites hU u) = a u := by
  have h := congrArg Prod.fst ((splitConfig hU hW hdisj hcov).apply_symm_apply (a, b))
  exact congrFun h u

private lemma splitConfig_symm_right {U W V : Finset Site} (hU : U ≤ V) (hW : W ≤ V)
    (hdisj : Disjoint U W) (hcov : ∀ x ∈ V, x ∈ U ∨ x ∈ W)
    (a : U → Bool) (b : W → Bool) (w : W) :
    (splitConfig hU hW hdisj hcov).symm (a, b) (includeSites hW w) = b w := by
  have h := congrArg Prod.snd ((splitConfig hU hW hdisj hcov).apply_symm_apply (a, b))
  exact congrFun h w

private lemma inclusion_splitConfig_symm {U W V : Finset Site} (hU : U ≤ V) (hW : W ≤ V)
    (hdisj : Disjoint U W) (hcov : ∀ x ∈ V, x ∈ U ∨ x ∈ W)
    (B : Op U) (a₁ a₂ : U → Bool) (b₁ b₂ : W → Bool) :
    inclusion hU B ((splitConfig hU hW hdisj hcov).symm (a₁, b₁))
      ((splitConfig hU hW hdisj hcov).symm (a₂, b₂)) =
      if b₁ = b₂ then B a₁ a₂ else 0 := by
  rw [inclusion, embedHom_apply]
  set s := (splitConfig hU hW hdisj hcov).symm (a₁, b₁)
  set t := (splitConfig hU hW hdisj hcov).symm (a₂, b₂)
  by_cases hb : b₁ = b₂
  · rw [if_pos hb]
    have hagree : ∀ v : V, v ∉ Set.range (includeSites hU) → s v = t v := by
      intro ⟨x, hx⟩ hv
      have hxU : x ∉ U := fun hxU => hv ⟨⟨x, hxU⟩, rfl⟩
      have hxW : x ∈ W := (hcov x hx).resolve_left hxU
      have hvW : (⟨x, hx⟩ : V) = includeSites hW ⟨x, hxW⟩ := rfl
      rw [hvW]
      dsimp only [s, t]
      rw [splitConfig_symm_right, splitConfig_symm_right, hb]
    rw [embed_apply_of (includeSites hU) B hagree]
    have hs : s ∘ includeSites hU = a₁ := funext (splitConfig_symm_left hU hW hdisj hcov a₁ b₁)
    have ht : t ∘ includeSites hU = a₂ := funext (splitConfig_symm_left hU hW hdisj hcov a₂ b₂)
    rw [hs, ht]
  · rw [if_neg hb]
    have hnot : ¬ ∀ v : V, v ∉ Set.range (includeSites hU) → s v = t v := by
      intro hagree
      apply hb
      ext w
      have hw : includeSites hW w ∉ Set.range (includeSites hU) := by
        rintro ⟨u, hu⟩
        have hval : u.1 = w.1 := congrArg Subtype.val hu
        exact Finset.disjoint_left.mp hdisj (hval ▸ u.2) w.2
      have hst := hagree (includeSites hW w) hw
      dsimp only [s, t] at hst
      rw [splitConfig_symm_right, splitConfig_symm_right] at hst
      exact hst
    exact embed_apply_of_not (includeSites hU) B hnot

private lemma trace_prod_inclusion {U W V : Finset Site} (hU : U ≤ V) (hW : W ≤ V)
    (hdisj : Disjoint U W) (hcov : ∀ x ∈ V, x ∈ U ∨ x ∈ W)
    (R₁ : Op U) (R₂ : Op W) (hR₂ : R₂.trace = 1) (B : Op U) :
    (∑ s : V → Bool, ∑ t : V → Bool,
      R₁ (fun u => s (includeSites hU u)) (fun u => t (includeSites hU u)) *
      R₂ (fun w => s (includeSites hW w)) (fun w => t (includeSites hW w)) *
      inclusion hU B t s) =
    ∑ a₁ : U → Bool, ∑ a₂ : U → Bool, R₁ a₁ a₂ * B a₂ a₁ := by
  let e := splitConfig hU hW hdisj hcov
  trans (∑ p : (U → Bool) × (W → Bool), ∑ q : (U → Bool) × (W → Bool),
      R₁ (fun u => e.symm p (includeSites hU u)) (fun u => e.symm q (includeSites hU u)) *
      R₂ (fun w => e.symm p (includeSites hW w)) (fun w => e.symm q (includeSites hW w)) *
      inclusion hU B (e.symm q) (e.symm p))
  · symm
    refine Fintype.sum_equiv e.symm _ _ fun p => ?_
    exact Fintype.sum_equiv e.symm _ _ fun q => rfl
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (a₁ a₂ : U → Bool) (b₁ b₂ : W → Bool),
      R₁ (fun u => e.symm (a₁, b₁) (includeSites hU u))
        (fun u => e.symm (a₂, b₂) (includeSites hU u)) *
      R₂ (fun w => e.symm (a₁, b₁) (includeSites hW w))
        (fun w => e.symm (a₂, b₂) (includeSites hW w)) *
      inclusion hU B (e.symm (a₂, b₂)) (e.symm (a₁, b₁)) =
      if b₂ = b₁ then R₁ a₁ a₂ * R₂ b₁ b₂ * B a₂ a₁ else 0 := by
    intro a₁ a₂ b₁ b₂
    have ha₁ : (fun u => e.symm (a₁, b₁) (includeSites hU u)) = a₁ :=
      funext (splitConfig_symm_left hU hW hdisj hcov a₁ b₁)
    have ha₂ : (fun u => e.symm (a₂, b₂) (includeSites hU u)) = a₂ :=
      funext (splitConfig_symm_left hU hW hdisj hcov a₂ b₂)
    have hb₁ : (fun w => e.symm (a₁, b₁) (includeSites hW w)) = b₁ :=
      funext (splitConfig_symm_right hU hW hdisj hcov a₁ b₁)
    have hb₂ : (fun w => e.symm (a₂, b₂) (includeSites hW w)) = b₂ :=
      funext (splitConfig_symm_right hU hW hdisj hcov a₂ b₂)
    rw [ha₁, ha₂, hb₁, hb₂, inclusion_splitConfig_symm hU hW hdisj hcov B a₂ a₁ b₂ b₁]
    split_ifs <;> ring
  simp_rw [hterm]
  have hcollapse : ∀ (a₁ : U → Bool) (b₁ : W → Bool) (a₂ : U → Bool),
      (∑ b₂ : W → Bool, if b₂ = b₁ then R₁ a₁ a₂ * R₂ b₁ b₂ * B a₂ a₁ else 0) =
      R₂ b₁ b₁ * (R₁ a₁ a₂ * B a₂ a₁) := by
    intro a₁ b₁ a₂
    rw [Finset.sum_eq_single b₁]
    · rw [if_pos rfl]; ring
    · intro b₂ _ hne; exact if_neg hne
    · intro h; exact (h (Finset.mem_univ b₁)).elim
  simp_rw [hcollapse]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [← Finset.sum_mul]
  have htr2 : (∑ b₁ : W → Bool, R₂ b₁ b₁) = 1 := by
    simpa [Matrix.trace, Matrix.diag] using hR₂
  rw [htr2, one_mul]

private lemma trace_prodRho_insert {ι : Type*} [DecidableEq ι] (supp : ι → Finset Site)
    (hdisj : Pairwise fun i j => Disjoint (supp i) (supp j))
    (ρ : ∀ i, Op (supp i)) (htr : ∀ i, (ρ i).trace = 1)
    {I : Finset ι} {j : ι} (hj : j ∉ I) (B : Op (I.biUnion supp)) :
    (∑ s : (insert j I).biUnion supp → Bool, ∑ t : (insert j I).biUnion supp → Bool,
      prodRho supp ρ (insert j I) s t *
        inclusion (biUnion_mono supp (Finset.subset_insert j I)) B t s) =
    ∑ s : I.biUnion supp → Bool, ∑ t : I.biUnion supp → Bool,
      prodRho supp ρ I s t * B t s := by
  let hU : I.biUnion supp ≤ (insert j I).biUnion supp :=
    biUnion_mono supp (Finset.subset_insert j I)
  let hW : supp j ≤ (insert j I).biUnion supp :=
    subset_biUnion supp (Finset.mem_insert_self j I)
  have hdisjUW : Disjoint (I.biUnion supp) (supp j) := by
    rw [Finset.disjoint_left]
    intro u huU huW
    rw [Finset.mem_biUnion] at huU
    obtain ⟨i, hi, hui⟩ := huU
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    exact Finset.disjoint_left.mp (hdisj hij) hui huW
  have hcovUW : ∀ x ∈ (insert j I).biUnion supp, x ∈ I.biUnion supp ∨ x ∈ supp j := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    rcases Finset.mem_insert.mp hi with rfl | hiI
    · exact Or.inr hxi
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, hiI, hxi⟩)
  have hfactor : ∀ s t : (insert j I).biUnion supp → Bool,
      prodRho supp ρ (insert j I) s t =
        prodRho supp ρ I (fun u => s (includeSites hU u)) (fun u => t (includeSites hU u)) *
          ρ j (fun w => s (includeSites hW w)) (fun w => t (includeSites hW w)) := by
    intro s t
    let g : ι → ℂ := fun i =>
      if hi : i ∈ insert j I then
        ρ i (fun v => s (includeSites (subset_biUnion supp hi) v))
          (fun v => t (includeSites (subset_biUnion supp hi) v))
      else 1
    have h1 : prodRho supp ρ (insert j I) s t = ∏ i ∈ insert j I, g i := by
      unfold prodRho
      rw [← Finset.prod_coe_sort (insert j I) g]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [g, dif_pos i.2]
    have h2 : ∏ i ∈ I, g i =
        prodRho supp ρ I (fun u => s (includeSites hU u)) (fun u => t (includeSites hU u)) := by
      unfold prodRho
      rw [← Finset.prod_coe_sort I g]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [g, dif_pos (Finset.mem_insert_of_mem i.2)]
      rfl
    have h3 : g j = ρ j (fun w => s (includeSites hW w)) (fun w => t (includeSites hW w)) := by
      simp only [g, dif_pos (Finset.mem_insert_self j I)]
    rw [h1, Finset.prod_insert hj, h2, h3, mul_comm]
  simp_rw [hfactor]
  exact trace_prod_inclusion hU hW hdisjUW hcovUW (prodRho supp ρ I) (ρ j) (htr j) B

private lemma trace_prodRho_inclusion_aux {ι : Type*} [DecidableEq ι] (supp : ι → Finset Site)
    (hdisj : Pairwise fun i j => Disjoint (supp i) (supp j))
    (ρ : ∀ i, Op (supp i)) (htr : ∀ i, (ρ i).trace = 1)
    (I K : Finset ι) :
    ∀ (J : Finset ι) (hJ : J = I ∪ K) (hIJ : I ⊆ J) (B : Op (I.biUnion supp)),
      (∑ s : J.biUnion supp → Bool, ∑ t : J.biUnion supp → Bool,
        prodRho supp ρ J s t * inclusion (biUnion_mono supp hIJ) B t s) =
      ∑ s : I.biUnion supp → Bool, ∑ t : I.biUnion supp → Bool,
        prodRho supp ρ I s t * B t s := by
  induction K using Finset.induction_on with
  | empty =>
    intro J hJ hIJ B
    have hEq : J = I := by simpa using hJ
    subst hEq
    simp_rw [inclusion_refl]
  | insert j K hj ih =>
    intro J hJ hIJ B
    by_cases hjI : j ∈ I
    · have hJ' : J = I ∪ K := by
        rw [hJ]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact Or.inl hjI
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      exact ih J hJ' hIJ B
    · have hjIK : j ∉ I ∪ K := by simp [hjI, hj]
      have hJ' : J = insert j (I ∪ K) := by rw [hJ, Finset.union_insert]
      subst hJ'
      have hsub1 : I ⊆ I ∪ K := Finset.subset_union_left
      have hsub2 : I ∪ K ⊆ insert j (I ∪ K) := Finset.subset_insert j (I ∪ K)
      have hinc : inclusion (biUnion_mono supp hIJ) B =
          inclusion (biUnion_mono supp hsub2) (inclusion (biUnion_mono supp hsub1) B) :=
        inclusion_trans (biUnion_mono supp hsub1) (biUnion_mono supp hsub2) B
      simp_rw [hinc]
      rw [trace_prodRho_insert supp hdisj ρ htr hjIK (inclusion (biUnion_mono supp hsub1) B)]
      exact ih (I ∪ K) rfl hsub1 B

private lemma trace_prodRho_inclusion {ι : Type*} [DecidableEq ι] (supp : ι → Finset Site)
    (hdisj : Pairwise fun i j => Disjoint (supp i) (supp j))
    (ρ : ∀ i, Op (supp i)) (htr : ∀ i, (ρ i).trace = 1)
    {I J : Finset ι} (hIJ : I ⊆ J) (B : Op (I.biUnion supp)) :
    (∑ s : J.biUnion supp → Bool, ∑ t : J.biUnion supp → Bool,
      prodRho supp ρ J s t * inclusion (biUnion_mono supp hIJ) B t s) =
    ∑ s : I.biUnion supp → Bool, ∑ t : I.biUnion supp → Bool,
      prodRho supp ρ I s t * B t s :=
  trace_prodRho_inclusion_aux supp hdisj ρ htr I (J \ I) J
    (Finset.union_sdiff_of_subset hIJ).symm hIJ B

private lemma trace_prodRho_empty {ι : Type*} (supp : ι → Finset Site)
    (ρ : ∀ i, Op (supp i)) :
    (∑ s : ((∅ : Finset ι).biUnion supp → Bool),
      ∑ t : ((∅ : Finset ι).biUnion supp → Bool),
        prodRho supp ρ ∅ s t * (1 : Op ((∅ : Finset ι).biUnion supp)) t s) = 1 := by
  have hempty : ∀ x : ↥((∅ : Finset ι).biUnion supp), False := fun x => by simpa using x.2
  let s₀ : (∅ : Finset ι).biUnion supp → Bool := fun x => (hempty x).elim
  have huniv : (Finset.univ : Finset ((∅ : Finset ι).biUnion supp → Bool)) = {s₀} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext x
    exact (hempty x).elim
  rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
  have h1 : prodRho supp ρ ∅ s₀ s₀ = 1 := by
    unfold prodRho
    have hI : (Finset.univ : Finset ↥(∅ : Finset ι)) = ∅ := by
      ext ⟨x, hx⟩
      simp at hx
    rw [hI, Finset.prod_empty]
  rw [h1, one_mul]
  simp [Matrix.one_apply]

private lemma trace_prodRho_one {ι : Type*} [DecidableEq ι] (supp : ι → Finset Site)
    (hdisj : Pairwise fun i j => Disjoint (supp i) (supp j))
    (ρ : ∀ i, Op (supp i)) (htr : ∀ i, (ρ i).trace = 1) (I : Finset ι) :
    (∑ s : I.biUnion supp → Bool, ∑ t : I.biUnion supp → Bool,
      prodRho supp ρ I s t * (1 : Op (I.biUnion supp)) t s) = 1 := by
  have h := trace_prodRho_inclusion supp hdisj ρ htr (Finset.empty_subset I)
    (1 : Op ((∅ : Finset ι).biUnion supp))
  rw [_root_.map_one] at h
  rw [h]
  exact trace_prodRho_empty supp ρ

/-- **Product states.** Density matrices on disjoint finite sets that cover the lattice define a
state. On the union of finitely many of these sets it is the tensor product. -/
theorem exists_productState {ι : Type*} (supp : ι → Finset Site)
    (hdisj : Pairwise fun i j => Disjoint (supp i) (supp j)) (hcover : ∀ u, ∃ i, u ∈ supp i)
    (ρ : ∀ i, Op (supp i)) (hρ : ∀ i, (ρ i).PosSemidef) (htr : ∀ i, (ρ i).trace = 1) :
    ∃ ω : State, ∀ (I : Finset ι) (X : Finset Site) (hX : ∀ i ∈ I, supp i ≤ X)
      (_ : ∀ u ∈ X, ∃ i ∈ I, u ∈ supp i) (A : Op X),
      ω (ofLocal X A) = ∑ s : X → Bool, ∑ t : X → Bool,
        (∏ i : I, ρ i (fun v => s (includeSites (hX i i.2) v))
          (fun v => t (includeSites (hX i i.2) v))) * A t s := by
  classical
  let idx : Site → ι := fun u => (hcover u).choose
  have hidx : ∀ u, u ∈ supp (idx u) := fun u => (hcover u).choose_spec
  let coverIdx : Finset Site → Finset ι := fun X => X.image idx
  have hX_le : ∀ X : Finset Site, X ≤ (coverIdx X).biUnion supp := by
    intro X u hu
    rw [Finset.mem_biUnion]
    exact ⟨idx u, Finset.mem_image_of_mem idx hu, hidx u⟩
  let φ : ∀ X : Finset Site, Op X →ₗ[ℂ] ℂ := fun X => {
    toFun := fun A =>
      ∑ s : (coverIdx X).biUnion supp → Bool, ∑ t : (coverIdx X).biUnion supp → Bool,
        prodRho supp ρ (coverIdx X) s t * inclusion (hX_le X) A t s
    map_add' := fun A B => by
      simp only [map_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c A => by
      have hsmul : inclusion (hX_le X) (c • A) = c • inclusion (hX_le X) A := by
        simp only [inclusion, embedHom_apply, embed_smul]
      simp only [hsmul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
  }
  have hφ_eq : ∀ (X : Finset Site) (I : Finset ι) (hXI : X ≤ I.biUnion supp) (A : Op X),
      φ X A = ∑ s : I.biUnion supp → Bool, ∑ t : I.biUnion supp → Bool,
        prodRho supp ρ I s t * inclusion hXI A t s := by
    intro X I hXI A
    let J := coverIdx X ∪ I
    have h1 : coverIdx X ⊆ J := Finset.subset_union_left
    have h2 : I ⊆ J := Finset.subset_union_right
    have hL := trace_prodRho_inclusion supp hdisj ρ htr h1 (inclusion (hX_le X) A)
    have hR := trace_prodRho_inclusion supp hdisj ρ htr h2 (inclusion hXI A)
    rw [← inclusion_trans (hX_le X) (biUnion_mono supp h1)] at hL
    rw [← inclusion_trans hXI (biUnion_mono supp h2)] at hR
    change (∑ s, ∑ t, prodRho supp ρ (coverIdx X) s t * inclusion (hX_le X) A t s) = _
    rw [← hL, hR]
  have hcompat : ∀ {X Y : Finset Site} (h : X ≤ Y) (A : Op X),
      φ Y (inclusion h A) = φ X A := by
    intro X Y h A
    rw [hφ_eq X (coverIdx Y) (h.trans (hX_le Y)) A]
    change (∑ s, ∑ t, prodRho supp ρ (coverIdx Y) s t *
      inclusion (hX_le Y) (inclusion h A) t s) = _
    rw [← inclusion_trans h (hX_le Y) A]
  have hone : ∀ X, φ X 1 = 1 := by
    intro X
    change (∑ s, ∑ t, prodRho supp ρ (coverIdx X) s t * inclusion (hX_le X) 1 t s) = 1
    rw [_root_.map_one]
    exact trace_prodRho_one supp hdisj ρ htr (coverIdx X)
  have hpos : ∀ X A, 0 ≤ φ X (star A * A) := by
    intro X A
    change 0 ≤ ∑ s, ∑ t, prodRho supp ρ (coverIdx X) s t *
      inclusion (hX_le X) (star A * A) t s
    rw [map_mul, map_star]
    exact prodRho_star_mul_nonneg supp ρ hρ (coverIdx X) (inclusion (hX_le X) A)
  obtain ⟨ω, hω⟩ := exists_state_of_family φ hcompat hone hpos
  refine ⟨ω, fun I X hX hcov A => ?_⟩
  have hEq : X = I.biUnion supp := by
    ext u
    rw [Finset.mem_biUnion]
    exact ⟨hcov u, fun ⟨i, hi, hui⟩ => hX i hi hui⟩
  subst hEq
  rw [hω (I.biUnion supp) A, hφ_eq (I.biUnion supp) I (le_refl _) A]
  simp_rw [inclusion_refl]
  rfl

end HoneycombXXZ
