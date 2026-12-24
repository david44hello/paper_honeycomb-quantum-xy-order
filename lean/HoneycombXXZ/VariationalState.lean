-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.LocalFacts
public import HoneycombXXZ.EnergyLimit

/-!
# The variational principle for periodic states of the infinite lattice
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

private lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma fieldBondTerm_zero {G : Type*} [Fintype G] [DecidableEq G]
    (Δ : ℝ) (a : Comp) (u v : SiteOf G) :
    fieldBondTerm Δ a (fun _ => 0) u v = bondTerm Δ u v := by
  simp [fieldBondTerm]

private lemma bondTerm_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (Δ : ℝ) {u v : V} (huv : u ≠ v) : (bondTerm Δ u v).IsHermitian := by
  have hterm (a : Axis) : (spin a u * spin a v)ᴴ = spin a u * spin a v := by
    rw [Matrix.conjTranspose_mul, (spin_isHermitian a v).eq, (spin_isHermitian a u).eq,
      spin_commute huv.symm]
  change (bondTerm Δ u v)ᴴ = bondTerm Δ u v
  unfold bondTerm
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, hterm .X, hterm .Y, hterm .Z]

private lemma openHamiltonian_zero_isHermitian (Δ : ℝ) (a : Comp) (C : Finset Cell) :
    (openHamiltonian Δ a C (fun _ => 0)).IsHermitian := by
  change (openHamiltonian Δ a C (fun _ => 0))ᴴ = openHamiltonian Δ a C (fun _ => 0)
  unfold openHamiltonian
  simp only [← Matrix.star_eq_conjTranspose, star_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => ?_
  by_cases hc : (c : Cell) + step α ∈ C
  · simp only [dif_pos hc, Matrix.star_eq_conjTranspose]
    rw [fieldBondTerm_zero]
    exact (bondTerm_isHermitian Δ (by simp)).eq
  · simp only [dif_neg hc, star_zero]

private def siteSet (C : Finset Cell) : Finset Site :=
  C ×ˢ (Finset.univ : Finset Bool)

private def siteMap (C : Finset Cell) (u : SiteOf C) : siteSet C :=
  ⟨(u.1.1, u.2), Finset.mem_product.mpr ⟨u.1.2, Finset.mem_univ u.2⟩⟩

private lemma siteMap_injective (C : Finset Cell) : Function.Injective (siteMap C) := by
  intro ⟨⟨c₁, hc₁⟩, s₁⟩ ⟨⟨c₂, hc₂⟩, s₂⟩ h
  have h1 : (c₁, s₁) = (c₂, s₂) := congr_arg Subtype.val h
  rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
  rfl

private lemma embed_bondTerm {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f) (Δ : ℝ) (u v : W) :
    embed f (bondTerm Δ u v) = bondTerm Δ (f u) (f v) := by
  simp only [bondTerm, embed_add, embed_smul, embed_mul hf, embed_spin hf]

private lemma ofLocal_bondTerm (X : Finset Site) (Δ : ℝ) (c : Cell) (α : Fin 3)
    (hu : (c, false) ∈ X) (hv : (c + step α, true) ∈ X) :
    ofLocal X (bondTerm Δ ⟨(c, false), hu⟩ ⟨(c + step α, true), hv⟩) = bondAt Δ (c, α) := by
  simp only [bondTerm, bondAt, map_add, map_mul, map_smul, ofLocal_spin]

private lemma ofLocal_embed_openHamiltonian_zero (Δ : ℝ) (a : Comp) (C : Finset Cell) :
    ofLocal (siteSet C) (embed (siteMap C) (openHamiltonian Δ a C (fun _ => 0))) =
      ∑ c ∈ C, ∑ α : Fin 3, if c + step α ∈ C then bondAt Δ (c, α) else 0 := by
  let fEmb : SiteOf C ↪ siteSet C := ⟨siteMap C, siteMap_injective C⟩
  change ofLocal (siteSet C) (embedHom fEmb (openHamiltonian Δ a C (fun _ => 0))) = _
  unfold openHamiltonian
  simp only [map_sum]
  rw [← Finset.sum_coe_sort C
    (fun c => ∑ α : Fin 3, if c + step α ∈ C then bondAt Δ (c, α) else 0)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => ?_
  by_cases hc : (c : Cell) + step α ∈ C
  · simp only [dif_pos hc, if_pos hc]
    rw [fieldBondTerm_zero, embedHom_apply, embed_bondTerm fEmb.injective]
    exact ofLocal_bondTerm (siteSet C) Δ c.1 α
      (Finset.mem_product.mpr ⟨c.2, Finset.mem_univ false⟩)
      (Finset.mem_product.mpr ⟨hc, Finset.mem_univ true⟩)
  · simp only [dif_neg hc, if_neg hc, map_zero]

private lemma sum_inside_le_sum_add_leavingBonds (C : Finset Cell) (f : Cell × Fin 3 → ℝ)
    {K : ℝ} (hK : ∀ b, |f b| ≤ K) :
    (∑ c ∈ C, ∑ α : Fin 3, if c + step α ∈ C then f (c, α) else 0) ≤
      (∑ c ∈ C, ∑ α : Fin 3, f (c, α)) + ((leavingBonds C).card : ℝ) * K := by
  have hsplit :
      (∑ c ∈ C, ∑ α : Fin 3, f (c, α)) =
        (∑ c ∈ C, ∑ α : Fin 3, if c + step α ∈ C then f (c, α) else 0) +
          ∑ b ∈ leavingBonds C, f b := by
    rw [leavingBonds, Finset.sum_filter, Finset.sum_product, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hc : c + step α ∈ C <;> simp [hc]
  have hbd : - ∑ b ∈ leavingBonds C, f b ≤ ((leavingBonds C).card : ℝ) * K := by
    rw [← Finset.sum_neg_distrib]
    calc
      ∑ b ∈ leavingBonds C, -f b ≤ ∑ _b ∈ leavingBonds C, K :=
        Finset.sum_le_sum fun b _ => (neg_le_abs (f b)).trans (hK b)
      _ = ((leavingBonds C).card : ℝ) * K := by
        rw [Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma sum_Ico_mul_periodic (P m : ℕ) (g : ℤ → ℝ)
    (hg : ∀ x k : ℤ, g (x + (P : ℤ) * k) = g x) :
    ∑ i ∈ Finset.Ico (0 : ℤ) ((P * m : ℕ) : ℤ), g i =
      (m : ℝ) * ∑ i ∈ Finset.Ico (0 : ℤ) (P : ℤ), g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    let a : ℤ := ((P * m : ℕ) : ℤ)
    have htop : ((P * (m + 1) : ℕ) : ℤ) = a + (P : ℤ) := by
      dsimp only [a]
      push_cast
      ring
    have hdisj : Disjoint (Finset.Ico (0 : ℤ) a) (Finset.Ico a (a + (P : ℤ))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    have hunion : Finset.Ico (0 : ℤ) a ∪ Finset.Ico a (a + (P : ℤ)) =
        Finset.Ico (0 : ℤ) (a + (P : ℤ)) := by
      have ha0 : 0 ≤ a := Nat.cast_nonneg _
      have hP0 : (0 : ℤ) ≤ P := Nat.cast_nonneg _
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    have hshift : ∑ i ∈ Finset.Ico a (a + (P : ℤ)), g i =
        ∑ i ∈ Finset.Ico (0 : ℤ) (P : ℤ), g i := by
      symm
      refine Finset.sum_bij (fun i _ => i + a) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi ⊢
        omega
      · intro i₁ _ i₂ _ h
        omega
      · intro j hj
        refine ⟨j - a, ?_, by omega⟩
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro i _
        have ha_eq : a = (P : ℤ) * (m : ℤ) := by
          dsimp only [a]
          push_cast
          ring
        rw [ha_eq, hg i (m : ℤ)]
    rw [htop, ← hunion, Finset.sum_union hdisj, ih, hshift]
    push_cast
    ring

private lemma sum_box_mul_periodic (P m : ℕ) (f : Cell → ℝ)
    (hf : ∀ c d : Cell, f (c + (P : ℤ) • d) = f c) :
    ∑ c ∈ box (P * m), f c = (m : ℝ) ^ 2 * ∑ c ∈ box P, f c := by
  unfold box
  rw [Finset.sum_product, Finset.sum_product]
  have hinner : ∀ x : ℤ,
      ∑ y ∈ Finset.Ico (0 : ℤ) ((P * m : ℕ) : ℤ), f (x, y) =
        (m : ℝ) * ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ), f (x, y) := by
    intro x
    refine sum_Ico_mul_periodic P m (fun y => f (x, y)) (fun y k => ?_)
    have h := hf (x, y) (0, k)
    simpa [Prod.smul_mk, smul_eq_mul] using h
  simp_rw [hinner, ← Finset.mul_sum]
  have houter :
      ∑ x ∈ Finset.Ico (0 : ℤ) ((P * m : ℕ) : ℤ),
          ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ), f (x, y) =
        (m : ℝ) * ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ), f (x, y) := by
    refine sum_Ico_mul_periodic P m (fun x => ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ), f (x, y))
      (fun x k => ?_)
    refine Finset.sum_congr rfl fun y _ => ?_
    have h := hf (x, y) (k, 0)
    simpa [Prod.smul_mk, smul_eq_mul] using h
  rw [houter]
  ring

private lemma isFolner_box_mul {P : ℕ} (hP : 0 < P) :
    IsFolner fun n => box (P * (n + 1)) := by
  let k : ℕ → ℕ := fun n => P * (n + 1) - 1
  have hk_eq : ∀ n, k n + 1 = P * (n + 1) := fun n => by
    dsimp only [k]
    have : 1 ≤ P * (n + 1) := Nat.mul_pos hP (Nat.succ_pos n)
    omega
  have hk_top : Tendsto k atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun n hn => ?_⟩
    dsimp only [k]
    have h1 : n + 1 ≤ P * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hP
    omega
  refine ⟨fun n => ?_, ?_⟩
  · dsimp only
    rw [← hk_eq n]
    exact isFolner_box.1 (k n)
  · have hcomp : (fun n => ((boundaryCells (box (P * (n + 1)))).card : ℝ) /
        (box (P * (n + 1))).card) =
        (fun m => ((boundaryCells (box (m + 1))).card : ℝ) / (box (m + 1)).card) ∘ k := by
      funext n
      dsimp only [Function.comp_apply]
      rw [hk_eq n]
    rw [hcomp]
    exact isFolner_box.2.comp hk_top

private lemma exists_conjTranspose_mul_self_fin :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ),
      A.IsHermitian → (∀ v : Fin m → ℂ, 0 ≤ (star v ⬝ᵥ A *ᵥ v).re) →
      ∃ B : Matrix (Fin m) (Fin m) ℂ, A = Bᴴ * B := by
  intro m
  induction m with
  | zero =>
    intro A _ _
    refine ⟨0, ?_⟩
    ext i j
    exact Fin.elim0 i
  | succ m ih =>
    intro A hA hpsd
    have hA_symm : ∀ i j, star (A j i) = A i j := fun i j => by
      have := congr_fun (congr_fun hA.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    have hzero_step : ∀ (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
        S.IsHermitian → (∀ v : Fin (m + 1) → ℂ, 0 ≤ (star v ⬝ᵥ S *ᵥ v).re) →
        ∃ B' : Matrix (Fin m) (Fin m) ℂ, ∀ i j : Fin m, S i.succ j.succ = (B'ᴴ * B') i j := by
      intro S hS_herm hS_psd
      let S' : Matrix (Fin m) (Fin m) ℂ := fun i j => S i.succ j.succ
      have hS'_herm : S'.IsHermitian := by
        change S'ᴴ = S'
        ext i j
        rw [Matrix.conjTranspose_apply]
        dsimp only [S']
        have h := congr_fun (congr_fun hS_herm.eq i.succ) j.succ
        rw [Matrix.conjTranspose_apply] at h
        exact h
      have hS'_psd : ∀ v : Fin m → ℂ, 0 ≤ (star v ⬝ᵥ S' *ᵥ v).re := fun v => by
        let w : Fin (m + 1) → ℂ := Fin.cons 0 v
        have hw : star w ⬝ᵥ S *ᵥ w = star v ⬝ᵥ S' *ᵥ v := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_succ, w, Fin.cons_zero,
            Fin.cons_succ, star_zero, zero_mul, mul_zero, zero_add, S']
        rw [← hw]
        exact hS_psd w
      obtain ⟨B', hB'⟩ := ih S' hS'_herm hS'_psd
      exact ⟨B', fun i j => congr_fun (congr_fun hB' i) j⟩
    have ha_im : (A 0 0).im = 0 := by
      have h := congr_arg Complex.im (hA_symm 0 0)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have ha_re : 0 ≤ (A 0 0).re := by
      let e0 : Fin (m + 1) → ℂ := fun k => if k = 0 then 1 else 0
      have he0_0 : e0 0 = 1 := if_pos rfl
      have he0_ne : ∀ k, k ≠ 0 → e0 k = 0 := fun k hk => if_neg hk
      have heval : star e0 ⬝ᵥ A *ᵥ e0 = A 0 0 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single 0]
        · rw [he0_0, star_one, one_mul, Finset.sum_eq_single 0]
          · rw [he0_0, mul_one]
          · intro j _ hj; rw [he0_ne j hj, mul_zero]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro i _ hi; rw [he0_ne i hi, star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have h0 := hpsd e0
      rw [heval] at h0
      exact h0
    rcases eq_or_lt_of_le ha_re with ha_zero | ha_pos
    · have ha0 : A 0 0 = 0 := Complex.ext ha_zero.symm ha_im
      have hA_row : ∀ j : Fin (m + 1), A 0 j = 0 := by
        intro j
        by_cases hj : j = 0
        · subst hj; exact ha0
        · have hsum2 : ∀ (f : Fin (m + 1) → ℂ), (∀ k, k ≠ 0 → k ≠ j → f k = 0) →
              ∑ k : Fin (m + 1), f k = f 0 + f j := fun f hf => by
            rw [← Finset.sum_subset (Finset.subset_univ ({0, j} : Finset (Fin (m + 1))))]
            · exact Finset.sum_pair (Ne.symm hj)
            · intro k _ hk
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              exact hf k hk.1 hk.2
          have hq_nonpos : (A 0 j).re ^ 2 + (A 0 j).im ^ 2 ≤ 0 := by
            by_contra hq_pos
            push_neg at hq_pos
            let q : ℝ := (A 0 j).re ^ 2 + (A 0 j).im ^ 2
            let t : ℝ := (|(A j j).re| + 1) / (2 * q)
            let c : ℂ := -(t : ℂ) * A 0 j
            let v : Fin (m + 1) → ℂ := fun k => if k = 0 then c else if k = j then 1 else 0
            have hv0 : v 0 = c := if_pos rfl
            have hvj : v j = 1 := by dsimp only [v]; rw [if_neg hj, if_pos rfl]
            have hv_other : ∀ k, k ≠ 0 → k ≠ j → v k = 0 := fun k hk0 hkj => by
              dsimp only [v]; rw [if_neg hk0, if_neg hkj]
            have heval : star v ⬝ᵥ A *ᵥ v = star c * A 0 j + star (A 0 j) * c + A j j := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
              rw [hsum2 _ (fun k hk0 hkj => by rw [hv_other k hk0 hkj, star_zero, zero_mul])]
              have hinner : ∀ i, ∑ k, A i k * v k = A i 0 * c + A i j := fun i => by
                rw [hsum2 _ (fun k hk0 hkj => by rw [hv_other k hk0 hkj, mul_zero])]
                rw [hv0, hvj, mul_one]
              rw [hinner 0, hinner j, hv0, hvj, ha0, zero_mul, zero_add, star_one, one_mul,
                ← hA_symm j 0, ← add_assoc]
            have hre_val : (star v ⬝ᵥ A *ᵥ v).re = -2 * t * q + (A j j).re := by
              rw [heval]
              dsimp only [c, q]
              simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.add_re,
                Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
              ring
            have h2tq : 2 * t * q = |(A j j).re| + 1 := by
              dsimp only [t]
              have h2q : 2 * q ≠ 0 := by linarith
              calc 2 * ((|(A j j).re| + 1) / (2 * q)) * q
                  = (2 * q) * ((|(A j j).re| + 1) / (2 * q)) := by ring
                _ = |(A j j).re| + 1 := mul_div_cancel₀ _ h2q
            have hge : 0 ≤ (star v ⬝ᵥ A *ᵥ v).re := hpsd v
            have habs : (A j j).re ≤ |(A j j).re| := le_abs_self _
            linarith
          have hre0 : (A 0 j).re = 0 := by nlinarith
          have him0 : (A 0 j).im = 0 := by nlinarith
          exact Complex.ext hre0 him0
      have hA_col : ∀ i : Fin (m + 1), A i 0 = 0 := fun i => by
        rw [← hA_symm i 0, hA_row i, star_zero]
      obtain ⟨B', hB'⟩ := hzero_step A hA hpsd
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Fin.cons (fun _ => (0 : ℂ)) (fun i => Fin.cons 0 (fun j => B' i j))
      refine ⟨B, ?_⟩
      ext k l
      rw [Matrix.mul_apply]
      simp_rw [Matrix.conjTranspose_apply]
      rw [Fin.sum_univ_succ]
      simp only [B, Fin.cons_zero, Fin.cons_succ, star_zero, zero_mul, zero_add]
      induction k using Fin.cases with
      | zero =>
        simp only [hA_row l, Fin.cons_zero, star_zero, zero_mul, Finset.sum_const_zero]
      | succ i =>
        induction l using Fin.cases with
        | zero =>
          simp only [hA_col i.succ, Fin.cons_zero, mul_zero, Finset.sum_const_zero]
        | succ j =>
          simp only [Fin.cons_succ]
          rw [hB' i j, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Matrix.conjTranspose_apply]
    · let r : ℝ := Real.sqrt (A 0 0).re
      have hr_pos : 0 < r := Real.sqrt_pos.mpr ha_pos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hr_sq : (r : ℂ) * (r : ℂ) = A 0 0 := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact Real.mul_self_sqrt ha_pos.le
        · simp [ha_im]
      let u : Fin (m + 1) → ℂ := fun j => A 0 j / (r : ℂ)
      have hu0 : u 0 = (r : ℂ) := by
        dsimp only [u]
        rw [← hr_sq, mul_div_cancel_right₀ _ hr_ne]
      let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i j => A i j - star (u i) * u j
      have hS_herm : S.IsHermitian := by
        change Sᴴ = S
        ext i j
        rw [Matrix.conjTranspose_apply]
        dsimp only [S]
        rw [star_sub, star_mul, star_star, hA_symm i j]
      have hS_row : ∀ j, S 0 j = 0 := fun j => by
        dsimp only [S]
        rw [hu0, Complex.star_def, Complex.conj_ofReal]
        dsimp only [u]
        rw [mul_div_cancel₀ _ hr_ne, sub_self]
      have hS_col : ∀ i, S i 0 = 0 := fun i => by
        have h := congr_fun (congr_fun hS_herm.eq i) 0
        rw [Matrix.conjTranspose_apply, hS_row i, star_zero] at h
        exact h.symm
      have hS_psd : ∀ v : Fin (m + 1) → ℂ, 0 ≤ (star v ⬝ᵥ S *ᵥ v).re := fun v => by
        let α : ℂ := (u ⬝ᵥ v) / (r : ℂ)
        let w : Fin (m + 1) → ℂ := fun k => if k = 0 then v 0 - α else v k
        have hw0 : w 0 = v 0 - α := if_pos rfl
        have hw_succ : ∀ i : Fin m, w i.succ = v i.succ := fun i => if_neg (Fin.succ_ne_zero i)
        have huw : u ⬝ᵥ w = 0 := by
          simp only [dotProduct, Fin.sum_univ_succ, hw0, hw_succ, hu0]
          have huv : u ⬝ᵥ v = (r : ℂ) * v 0 + ∑ i : Fin m, u i.succ * v i.succ := by
            simp only [dotProduct, Fin.sum_univ_succ, hu0]
          have hrα : (r : ℂ) * α = u ⬝ᵥ v := mul_div_cancel₀ _ hr_ne
          calc (r : ℂ) * (v 0 - α) + ∑ i : Fin m, u i.succ * v i.succ
              = ((r : ℂ) * v 0 + ∑ i : Fin m, u i.succ * v i.succ) - (r : ℂ) * α := by ring
            _ = u ⬝ᵥ v - u ⬝ᵥ v := by rw [← huv, hrα]
            _ = 0 := sub_self _
        have hSw_eq_Sv : star v ⬝ᵥ S *ᵥ v = star w ⬝ᵥ S *ᵥ w := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_succ, hS_row, hS_col,
            zero_mul, Finset.sum_const_zero, mul_zero, zero_add, hw_succ]
        have hSw_eq_Aw : star w ⬝ᵥ S *ᵥ w = star w ⬝ᵥ A *ᵥ w := by
          have h1 : star w ⬝ᵥ S *ᵥ w =
              star w ⬝ᵥ A *ᵥ w - ∑ i, ∑ j, star (w i) * (star (u i) * u j * w j) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, S, sub_mul, Finset.sum_sub_distrib,
              mul_sub]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          have h2 : star (u ⬝ᵥ w) * (u ⬝ᵥ w) =
              ∑ i, ∑ j, star (w i) * (star (u i) * u j * w j) := by
            simp only [dotProduct, star_sum, star_mul]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [h1, ← h2, huw, mul_zero, sub_zero]
        rw [hSw_eq_Sv, hSw_eq_Aw]
        exact hpsd w
      obtain ⟨B', hB'⟩ := hzero_step S hS_herm hS_psd
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Fin.cons u (fun i => Fin.cons 0 (fun j => B' i j))
      refine ⟨B, ?_⟩
      ext k l
      rw [Matrix.mul_apply]
      simp_rw [Matrix.conjTranspose_apply]
      rw [Fin.sum_univ_succ]
      simp only [B, Fin.cons_zero, Fin.cons_succ]
      induction k using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
        exact sub_eq_zero.mp (hS_row l)
      | succ i =>
        induction l using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact sub_eq_zero.mp (hS_col i.succ)
        | succ j =>
          simp only [Fin.cons_succ]
          have hBij : ∑ p : Fin m, star (B' p i) * B' p j = S i.succ j.succ := by
            rw [hB' i j, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Matrix.conjTranspose_apply]
          rw [hBij]
          dsimp only [S]
          ring

private lemma exists_conjTranspose_mul_self_of_psd {n : Type*} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℂ} (hN : N.IsHermitian) (hpsd : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ N *ᵥ v).re) :
    ∃ B : Matrix n n ℂ, N = Bᴴ * B := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := N.submatrix e.symm e.symm
  have hA_herm : A.IsHermitian := by
    change Aᴴ = A
    ext i j
    have := congr_fun (congr_fun hN.eq (e.symm i)) (e.symm j)
    simpa [A, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
  have hA_psd : ∀ v : Fin (Fintype.card n) → ℂ, 0 ≤ (star v ⬝ᵥ A *ᵥ v).re := fun v => by
    have heq : star v ⬝ᵥ A *ᵥ v = star (v ∘ e) ⬝ᵥ N *ᵥ (v ∘ e) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, A, Matrix.submatrix_apply,
        Function.comp_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      simp
    rw [heq]
    exact hpsd (v ∘ e)
  obtain ⟨B₀, hB₀⟩ := exists_conjTranspose_mul_self_fin (Fintype.card n) A hA_herm hA_psd
  refine ⟨B₀.submatrix e e, ?_⟩
  ext x y
  have hxy := congr_fun (congr_fun hB₀ (e x)) (e y)
  simp only [A, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hxy
  rw [hxy, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
  simp [Matrix.conjTranspose_apply, Matrix.submatrix_apply]

/-- The restriction of a state to a finite set of sites has expectation values at least the
ground-state energy of any Hermitian operator on these sites. -/
theorem State.groundEnergy_le (φ : State) (X : Finset Site) (M : Op X) (hM : M.IsHermitian) :
    groundEnergy M ≤ (φ (ofLocal X M)).re := by
  let N : Op X := M - (groundEnergy M : ℂ) • (1 : Op X)
  have hN_herm : N.IsHermitian := by
    change (M - (groundEnergy M : ℂ) • (1 : Op X))ᴴ = M - (groundEnergy M : ℂ) • (1 : Op X)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hM.eq, Complex.star_def, Complex.conj_ofReal]
  have hN_psd : ∀ v : (X → Bool) → ℂ, 0 ≤ (star v ⬝ᵥ N *ᵥ v).re := fun v => by
    have h1 : ((groundEnergy M : ℂ) • (1 : Op X)) *ᵥ v = (groundEnergy M : ℂ) • v := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, mul_ite, ite_mul]
    have h2 : star v ⬝ᵥ ((groundEnergy M : ℂ) • v) = (groundEnergy M : ℂ) * (star v ⬝ᵥ v) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hdot_sub : ∀ a b c : (X → Bool) → ℂ, a ⬝ᵥ (b - c) = a ⬝ᵥ b - a ⬝ᵥ c := fun a b c => by
      simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hsub : star v ⬝ᵥ N *ᵥ v =
        star v ⬝ᵥ M *ᵥ v - (groundEnergy M : ℂ) * (star v ⬝ᵥ v) := by
      change star v ⬝ᵥ (M - (groundEnergy M : ℂ) • (1 : Op X)) *ᵥ v = _
      rw [Matrix.sub_mulVec, hdot_sub, h1, h2]
    rw [hsub, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact sub_nonneg.mpr (groundEnergy_mul_le M v)
  obtain ⟨B, hNB⟩ := exists_conjTranspose_mul_self_of_psd hN_herm hN_psd
  have hnonneg : (0 : ℂ) ≤ φ (ofLocal X N) := by
    rw [hNB, ← Matrix.star_eq_conjTranspose, map_mul, map_star]
    exact φ.nonneg (ofLocal X B)
  have hre0 : 0 ≤ (φ (ofLocal X N)).re := by
    simpa using (RCLike.nonneg_iff.mp hnonneg).1
  have hval : φ (ofLocal X N) = φ (ofLocal X M) - (groundEnergy M : ℂ) := by
    change φ.toLinearMap (ofLocal X (M - (groundEnergy M : ℂ) • (1 : Op X))) =
      φ.toLinearMap (ofLocal X M) - (groundEnergy M : ℂ)
    rw [map_sub, map_smul, _root_.map_one, map_sub, map_smul, φ.map_one, smul_eq_mul, mul_one]
  rw [hval, Complex.sub_re, Complex.ofReal_re] at hre0
  linarith

private lemma groundEnergy_openHamiltonian_zero_le (φ : State) (Δ : ℝ) (a : Comp)
    (C : Finset Cell) :
    groundEnergy (openHamiltonian Δ a C (fun _ => 0)) ≤
      ∑ c ∈ C, ∑ α : Fin 3, if c + step α ∈ C then (φ (bondAt Δ (c, α))).re else 0 := by
  let M : Op (siteSet C) := embed (siteMap C) (openHamiltonian Δ a C (fun _ => 0))
  have hM : M.IsHermitian := by
    change (embed (siteMap C) (openHamiltonian Δ a C (fun _ => 0)))ᴴ = _
    rw [← embed_conjTranspose, (openHamiltonian_zero_isHermitian Δ a C).eq]
  have h1 : groundEnergy (openHamiltonian Δ a C (fun _ => 0)) = groundEnergy M :=
    (groundEnergy_embed (siteMap_injective C) _).symm
  have h2 : groundEnergy M ≤ (φ (ofLocal (siteSet C) M)).re := φ.groundEnergy_le (siteSet C) M hM
  rw [h1]
  refine h2.trans_eq ?_
  change (φ.toLinearMap (ofLocal (siteSet C)
    (embed (siteMap C) (openHamiltonian Δ a C (fun _ => 0))))).re = _
  rw [ofLocal_embed_openHamiltonian_zero Δ a C]
  simp only [map_sum, re_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => ?_
  by_cases hc : c + step α ∈ C
  · simp only [if_pos hc]
  · simp only [if_neg hc, map_zero, Complex.zero_re]

/-- **Variational principle.** A state whose bond energies are periodic with period `P` in both
directions has at least the ground-state energy: `ε₀(Δ)` is at most the mean energy per site. -/
theorem State.energyDensity_le (φ : State) {Δ e : ℝ} {a : Comp} {P : ℕ} (hP : 0 < P)
    (hper : ∀ (c d : Cell) (α : Fin 3),
      φ (bondAt Δ (c + (P : ℤ) • d, α)) = φ (bondAt Δ (c, α)))
    (he : IsEnergyDensity Δ a (fun _ => 0) e) :
    e ≤ (∑ c ∈ box P, ∑ α : Fin 3, (φ (bondAt Δ (c, α))).re) / (2 * P ^ 2) := by
  let f : Cell × Fin 3 → ℝ := fun b => (φ (bondAt Δ b)).re
  let S : ℝ := ∑ c ∈ box P, ∑ α : Fin 3, f (c, α)
  let K : ℝ := ∑ c ∈ box P, ∑ α : Fin 3, |f (c, α)|
  have hK_nonneg : 0 ≤ K :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK_bound : ∀ b : Cell × Fin 3, |f b| ≤ K := by
    intro ⟨c, α⟩
    have hnz : (0 : ℤ) < P := by exact_mod_cast hP
    let r : Cell := (c.1 % (P : ℤ), c.2 % (P : ℤ))
    let q : Cell := (c.1 / (P : ℤ), c.2 / (P : ℤ))
    have hr : r ∈ box P := Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt hnz), Int.emod_lt_of_pos _ hnz⟩,
       Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt hnz), Int.emod_lt_of_pos _ hnz⟩⟩
    have hc : r + (P : ℤ) • q = c := by
      apply Prod.ext
      · change c.1 % (P : ℤ) + (P : ℤ) * (c.1 / (P : ℤ)) = c.1
        linarith [Int.emod_add_ediv_mul c.1 (P : ℤ)]
      · change c.2 % (P : ℤ) + (P : ℤ) * (c.2 / (P : ℤ)) = c.2
        linarith [Int.emod_add_ediv_mul c.2 (P : ℤ)]
    have hfeq : f (c, α) = f (r, α) := by
      dsimp only [f]
      rw [← hc, hper r q α]
    rw [hfeq]
    calc
      |f (r, α)| ≤ ∑ α' : Fin 3, |f (r, α')| :=
        Finset.single_le_sum (f := fun α' => |f (r, α')|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ α)
      _ ≤ ∑ c' ∈ box P, ∑ α' : Fin 3, |f (c', α')| :=
        Finset.single_le_sum (f := fun c' => ∑ α' : Fin 3, |f (c', α')|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hr
  let C : ℕ → Finset Cell := fun n => box (P * (n + 1))
  have hFolner : IsFolner C := isFolner_box_mul hP
  have hu : Tendsto (fun n => groundEnergy (openHamiltonian Δ a (C n) (fun _ => 0)) /
      (2 * ((C n).card : ℝ))) atTop (𝓝 e) := he C hFolner
  have hv : Tendsto (fun n => S / (2 * (P : ℝ) ^ 2) +
      (3 * K / 2) * (((boundaryCells (C n)).card : ℝ) / ((C n).card : ℝ)))
      atTop (𝓝 (S / (2 * (P : ℝ) ^ 2))) := by
    have h := (tendsto_const_nhds (x := S / (2 * (P : ℝ) ^ 2))).add
      ((tendsto_const_nhds (x := 3 * K / 2)).mul hFolner.2)
    simpa only [mul_zero, add_zero] using h
  refine le_of_tendsto_of_tendsto hu hv (Eventually.of_forall fun n => ?_)
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hcard_nat : (C n).card = (P * (n + 1)) ^ 2 := card_box (P * (n + 1))
  have hcard_pos : (0 : ℝ) < ((C n).card : ℝ) := by
    rw [hcard_nat]
    push_cast
    positivity
  have hcard_real : ((C n).card : ℝ) = (P : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hcard_nat]
    push_cast
    ring
  have hge := groundEnergy_openHamiltonian_zero_le φ Δ a (C n)
  have hin := sum_inside_le_sum_add_leavingBonds (C n) f hK_bound
  have hper_sum : (∑ c ∈ C n, ∑ α : Fin 3, f (c, α)) = ((n + 1 : ℕ) : ℝ) ^ 2 * S := by
    refine sum_box_mul_periodic P (n + 1) (fun c => ∑ α : Fin 3, f (c, α)) (fun c d => ?_)
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [f]
    rw [hper c d α]
  have hleav : ((leavingBonds (C n)).card : ℝ) ≤ 3 * ((boundaryCells (C n)).card : ℝ) := by
    exact_mod_cast card_leavingBonds_le (C n)
  have h1 : groundEnergy (openHamiltonian Δ a (C n) (fun _ => 0)) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * S + ((leavingBonds (C n)).card : ℝ) * K := by
    calc
      groundEnergy (openHamiltonian Δ a (C n) (fun _ => 0))
        ≤ ∑ c ∈ C n, ∑ α : Fin 3, if c + step α ∈ C n then f (c, α) else 0 := hge
      _ ≤ (∑ c ∈ C n, ∑ α : Fin 3, f (c, α)) + ((leavingBonds (C n)).card : ℝ) * K := hin
      _ = ((n + 1 : ℕ) : ℝ) ^ 2 * S + ((leavingBonds (C n)).card : ℝ) * K := by rw [hper_sum]
  have hnum : groundEnergy (openHamiltonian Δ a (C n) (fun _ => 0)) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * S + 3 * ((boundaryCells (C n)).card : ℝ) * K := by
    have h2 : ((leavingBonds (C n)).card : ℝ) * K ≤ 3 * ((boundaryCells (C n)).card : ℝ) * K :=
      mul_le_mul_of_nonneg_right hleav hK_nonneg
    linarith
  have h2pos : (0 : ℝ) < 2 * ((C n).card : ℝ) := by linarith
  calc
    groundEnergy (openHamiltonian Δ a (C n) (fun _ => 0)) / (2 * ((C n).card : ℝ))
      ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * S + 3 * ((boundaryCells (C n)).card : ℝ) * K) /
          (2 * ((C n).card : ℝ)) :=
        div_le_div_of_nonneg_right hnum h2pos.le
    _ = ((n + 1 : ℕ) : ℝ) ^ 2 * S / (2 * ((C n).card : ℝ)) +
          (3 * ((boundaryCells (C n)).card : ℝ) * K) / (2 * ((C n).card : ℝ)) :=
        add_div _ _ _
    _ = S / (2 * (P : ℝ) ^ 2) +
          (3 * K / 2) * (((boundaryCells (C n)).card : ℝ) / ((C n).card : ℝ)) := by
        congr 1
        · rw [hcard_real, show 2 * ((P : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) =
              ((n + 1 : ℕ) : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) by ring]
          exact mul_div_mul_left S (2 * (P : ℝ) ^ 2)
            (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
        · rw [div_mul_div_comm]
          congr 1
          ring

end HoneycombXXZ
