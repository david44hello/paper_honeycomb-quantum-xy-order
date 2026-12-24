-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.ReflectionPositivity
public import HoneycombXXZ.SpinEnergy
public import HoneycombXXZ.Lattice

/-!
# Reflection positivity for a finite bond system with a reflection

A finite set of sites carries bonds from `A`-sites to `B`-sites and a reflection `r` that exchanges
the sublattices, maps bonds to bonds, and exchanges a "left" half and its complement. Every bond
lies inside one half, or joins a site and its mirror image.
-/

@[expose] public section

open scoped Matrix Kronecker

noncomputable section

namespace HoneycombXXZ

private lemma kron_apply {m : Type*} (A B : Matrix m m ℂ) (i j : m × m) :
    (A ⊗ₖ B) i j = A i.1 j.1 * B i.2 j.2 := by
  simp [Matrix.kronecker]

private lemma kronecker_add_left {m : Type*} (A B C : Matrix m m ℂ) :
    (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, kron_apply, add_mul]

private lemma kronecker_add_right {m : Type*} (A B C : Matrix m m ℂ) :
    A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, kron_apply, mul_add]

private lemma kronecker_sub_left {m : Type*} (A B C : Matrix m m ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, kron_apply, sub_mul]

private lemma kronecker_sub_right {m : Type*} (A B C : Matrix m m ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, kron_apply, mul_sub]

private lemma kronecker_neg_left {m : Type*} (A B : Matrix m m ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.neg_apply, kron_apply, neg_mul]

private lemma kronecker_neg_right {m : Type*} (A B : Matrix m m ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.neg_apply, kron_apply, mul_neg]

private lemma kronecker_smul_left {m : Type*} (c : ℂ) (A B : Matrix m m ℂ) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.smul_apply, kron_apply, smul_eq_mul, mul_assoc]

private lemma kronecker_smul_right {m : Type*} (c : ℂ) (A B : Matrix m m ℂ) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.smul_apply, kron_apply, smul_eq_mul]
  ring

private lemma kronecker_sum_left {m ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ)
    (B : Matrix m m ℂ) :
    (∑ k ∈ s, f k) ⊗ₖ B = ∑ k ∈ s, (f k ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_sum_right {m ι : Type*} (A : Matrix m m ℂ) (s : Finset ι)
    (f : ι → Matrix m m ℂ) :
    A ⊗ₖ (∑ k ∈ s, f k) = ∑ k ∈ s, (A ⊗ₖ f k) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron_apply, Matrix.sum_apply, Finset.mul_sum]

private lemma kronecker_one_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix m m ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

private lemma kronecker_conjTranspose {m : Type*} (A B : Matrix m m ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, kron_apply, star_mul]
  ring

private lemma kronecker_mul_kronecker {m : Type*} [Fintype m]
    (A₁ B₁ A₂ B₂ : Matrix m m ℂ) :
    (A₁ ⊗ₖ B₁) * (A₂ ⊗ₖ B₂) = (A₁ * A₂) ⊗ₖ (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kron_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  ring

private lemma map_star_add {m : Type*} (A B : Matrix m m ℂ) :
    (A + B).map star = A.map star + B.map star := by
  ext i j; simp [Matrix.map_apply]

private lemma map_star_sub {m : Type*} (A B : Matrix m m ℂ) :
    (A - B).map star = A.map star - B.map star := by
  ext i j; simp [Matrix.map_apply]

private lemma map_star_neg {m : Type*} (A : Matrix m m ℂ) :
    (-A).map star = -(A.map star) := by
  ext i j; simp [Matrix.map_apply]

private lemma map_star_ofReal_smul {m : Type*} (r : ℝ) (A : Matrix m m ℂ) :
    ((r : ℂ) • A).map star = (r : ℂ) • A.map star := by
  ext i j; simp [Matrix.map_apply, Complex.star_def]

private lemma map_star_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℂ).map star = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma map_star_mul {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.star_def, map_sum, map_mul]

private lemma map_star_sum {m ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ) :
    (∑ k ∈ s, f k).map star = ∑ k ∈ s, (f k).map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Complex.star_def, map_sum]

private lemma conjTranspose_sum {m ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ) :
    (∑ k ∈ s, f k)ᴴ = ∑ k ∈ s, (f k)ᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Complex.star_def, map_sum]

private lemma submatrix_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A B : Matrix n n ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e (fun k => A (e i) (e k) * B (e k) (e j))
    (fun k => A (e i) k * B k (e j)) (fun _ => rfl)).symm

private lemma submatrix_one_self {m n : Type*} [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) : (1 : Matrix n n ℂ).submatrix e e = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

private lemma spin_apply_of {V : Type*} (a : Axis) (u : V) {s t : V → Bool}
    (h : ∀ v, v ≠ u → s v = t v) :
    spin a u s t = spinMatrix a (s u) (t u) :=
  embed_apply_of (fun _ : Unit => u) (fun s t => spinMatrix a (s ()) (t ()))
    (fun v hv => h v (fun hvu => hv ⟨(), hvu.symm⟩))

private lemma spin_apply_of_not {V : Type*} (a : Axis) (u : V) {s t : V → Bool}
    (h : ¬ ∀ v, v ≠ u → s v = t v) :
    spin a u s t = 0 :=
  embed_apply_of_not (fun _ : Unit => u) (fun s t => spinMatrix a (s ()) (t ()))
    (fun hall => h (fun v hv => hall v (by rintro ⟨⟨⟩, rfl⟩; exact hv rfl)))

private lemma spin_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] (b : Axis) (u : V) :
    (spin b u)ᴴ = spin b u :=
  spin_isHermitian b u

private lemma spinMatrix_flip_conj (a : Axis) (x y : Bool) :
    (if x = y then (1 : ℂ) else -1) * spinMatrix a (!x) (!y) = -star (spinMatrix a x y) := by
  cases a <;> cases x <;> cases y <;> simp [spinMatrix, Complex.star_def] <;> ring

private def flipCfg {W : Type*} (s : W → Bool) : W → Bool := fun w => !(s w)

private lemma flipCfg_flipCfg {W : Type*} (s : W → Bool) :
    flipCfg (flipCfg s) = s := by
  funext w; simp [flipCfg]

private lemma eq_flipCfg_iff {W : Type*} (s t : W → Bool) :
    s = flipCfg t ↔ t = flipCfg s :=
  ⟨fun h => by rw [h, flipCfg_flipCfg], fun h => by rw [h, flipCfg_flipCfg]⟩

private def flipSign {W : Type*} [Fintype W] (s : W → Bool) : ℂ :=
  ∏ w : W, if s w then (-1 : ℂ) else 1

private lemma star_flipSign {W : Type*} [Fintype W] (s : W → Bool) :
    star (flipSign s) = flipSign s := by
  unfold flipSign
  rw [Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  cases s w <;> simp

private lemma flipSign_mul_self {W : Type*} [Fintype W] (s : W → Bool) :
    flipSign s * flipSign s = 1 := by
  unfold flipSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  cases s w <;> norm_num

private lemma flipSign_factor_mul (x y : Bool) :
    (if !x then (-1 : ℂ) else 1) * (if !y then (-1 : ℂ) else 1) =
      if x = y then 1 else -1 := by
  cases x <;> cases y <;> simp <;> norm_num

private def flipUnitary (W : Type*) [Fintype W] [DecidableEq W] : Op W :=
  fun s t => if t = flipCfg s then flipSign s else 0

private lemma flipUnitary_conjTranspose_apply {W : Type*} [Fintype W] [DecidableEq W]
    (s t : W → Bool) :
    (flipUnitary W)ᴴ s t = if t = flipCfg s then flipSign (flipCfg s) else 0 := by
  rw [Matrix.conjTranspose_apply]
  unfold flipUnitary
  by_cases h : t = flipCfg s
  · have h' : s = flipCfg t := (eq_flipCfg_iff s t).mpr h
    rw [if_pos h, if_pos h', star_flipSign, h]
  · have h' : s ≠ flipCfg t := fun hs => h ((eq_flipCfg_iff s t).mp hs)
    rw [if_neg h, if_neg h', star_zero]

private lemma flipUnitary_conjTranspose_mul (W : Type*) [Fintype W] [DecidableEq W] :
    (flipUnitary W)ᴴ * flipUnitary W = 1 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (flipCfg s)]
  · rw [flipUnitary_conjTranspose_apply, if_pos rfl, flipUnitary, flipCfg_flipCfg]
    by_cases h : s = t
    · subst h; rw [if_pos rfl, if_pos rfl, flipSign_mul_self]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  · intro k _ hk
    rw [flipUnitary_conjTranspose_apply, if_neg hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma flipUnitary_mul_conjTranspose (W : Type*) [Fintype W] [DecidableEq W] :
    flipUnitary W * (flipUnitary W)ᴴ = 1 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (flipCfg s)]
  · rw [flipUnitary, if_pos rfl, flipUnitary_conjTranspose_apply, flipCfg_flipCfg]
    by_cases h : s = t
    · subst h; rw [if_pos rfl, if_pos rfl, flipSign_mul_self]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  · intro k _ hk
    rw [flipUnitary, if_neg hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma flipUnitary_conj_apply {W : Type*} [Fintype W] [DecidableEq W]
    (M : Op W) (s t : W → Bool) :
    ((flipUnitary W)ᴴ * M * flipUnitary W) s t =
      flipSign (flipCfg s) * flipSign (flipCfg t) * M (flipCfg s) (flipCfg t) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipCfg t)]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (flipCfg s)]
    · rw [flipUnitary_conjTranspose_apply, if_pos rfl, flipUnitary, flipCfg_flipCfg, if_pos rfl]
      ring
    · intro k _ hk
      rw [flipUnitary_conjTranspose_apply, if_neg hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hkt : t ≠ flipCfg k := fun h => hk ((eq_flipCfg_iff t k).mp h)
    rw [flipUnitary, if_neg hkt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma flipUnitary_conj_spin {W : Type*} [Fintype W] [DecidableEq W]
    (a : Axis) (u : W) :
    (flipUnitary W)ᴴ * spin a u * flipUnitary W = -(spin a u).map star := by
  ext s t
  rw [flipUnitary_conj_apply, Matrix.neg_apply, Matrix.map_apply]
  by_cases h : ∀ w, w ≠ u → s w = t w
  · have hflip : ∀ w, w ≠ u → flipCfg s w = flipCfg t w := fun w hw => by
      simp [flipCfg, h w hw]
    rw [spin_apply_of a u hflip, spin_apply_of a u h]
    have hsign : flipSign (flipCfg s) * flipSign (flipCfg t) =
        if s u = t u then (1 : ℂ) else -1 := by
      unfold flipSign
      rw [← Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single u]
      · exact flipSign_factor_mul (s u) (t u)
      · intro w _ hwu
        calc
          (if flipCfg s w then (-1 : ℂ) else 1) * (if flipCfg t w then (-1 : ℂ) else 1)
            = if s w = t w then (1 : ℂ) else -1 := flipSign_factor_mul (s w) (t w)
          _ = 1 := if_pos (h w hwu)
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [hsign]
    exact spinMatrix_flip_conj a (s u) (t u)
  · have hflip : ¬ ∀ w, w ≠ u → flipCfg s w = flipCfg t w := by
      intro h'; apply h; intro w hw
      have := congr_arg Bool.not (h' w hw)
      simpa [flipCfg] using this
    rw [spin_apply_of_not a u hflip, spin_apply_of_not a u h]
    simp

private lemma sublatticeSign_not (s : Bool) : sublatticeSign (!s) = -sublatticeSign s := by
  cases s <;> norm_num [sublatticeSign]

private lemma sublatticeSign_mul_self (s : Bool) : sublatticeSign s * sublatticeSign s = 1 := by
  cases s <;> norm_num [sublatticeSign]

private lemma fieldBondTerm_symm {G : Type*} [Fintype G] [DecidableEq G] (Δ : ℝ) (a : Comp)
    (h : SiteOf G → ℝ) {u v : SiteOf G} (huv : u ≠ v) :
    fieldBondTerm Δ a h u v = fieldBondTerm Δ a h v u := by
  unfold fieldBondTerm bondTerm
  rw [spin_commute (a := .X) (b := .X) huv,
    spin_commute (a := .Y) (b := .Y) huv,
    spin_commute (a := .Z) (b := .Z) huv]
  have h1 : ((a.coupling Δ * (h u - h v) : ℝ) : ℂ) • (staggered a u - staggered a v) =
      ((a.coupling Δ * (h v - h u) : ℝ) : ℂ) • (staggered a v - staggered a u) := by
    ext s t
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    ring
  have h2 : (h u - h v) ^ 2 = (h v - h u) ^ 2 := by ring
  rw [h1, h2]

private lemma cross_rearrange {M : Type*} [AddCommGroup M] (x₀ x₁ x₂ a b c : M) :
    (-x₁ + -x₂) + a + b - x₀ - c - c = (a - c) + (b - c) - (x₀ + x₁ + x₂) := by
  abel

private lemma twoHalves_rearrange {M : Type*} [AddCommGroup M] (l₁ r₁ l₂ r₂ s : M) :
    l₁ + r₁ + (l₂ + r₂ - s) = -(-(l₁ + l₂) + -(r₁ + r₂) + s) := by
  abel

/-- A finite system of bonds with a reflection that exchanges two halves. -/
structure ReflectedBonds (G β : Type*) where
  /-- the `A`-end of a bond -/
  aEnd : β → SiteOf G
  /-- the `B`-end of a bond -/
  bEnd : β → SiteOf G
  aEnd_snd : ∀ b, (aEnd b).2 = false
  bEnd_snd : ∀ b, (bEnd b).2 = true
  /-- the reflection of the sites -/
  mirror : SiteOf G → SiteOf G
  mirror_mirror : ∀ u, mirror (mirror u) = u
  mirror_snd : ∀ u, (mirror u).2 = !u.2
  /-- the reflection of the bonds -/
  mirrorBond : β → β
  aEnd_mirrorBond : ∀ b, aEnd (mirrorBond b) = mirror (bEnd b)
  bEnd_mirrorBond : ∀ b, bEnd (mirrorBond b) = mirror (aEnd b)
  mirrorBond_mirrorBond : ∀ b, mirrorBond (mirrorBond b) = b
  /-- the left half -/
  left : SiteOf G → Bool
  left_mirror : ∀ u, left (mirror u) = !left u
  inside_or_crossing : ∀ b, left (aEnd b) = left (bEnd b) ∨ bEnd b = mirror (aEnd b)

namespace ReflectedBonds

variable {G β : Type*} [Fintype G] [DecidableEq G] [Fintype β] (R : ReflectedBonds G β)

/-- The Hamiltonian `H_Δ(h)` of the bond system. -/
def hamiltonian (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ) : Op (SiteOf G) :=
  ∑ b, fieldBondTerm Δ a h (R.aEnd b) (R.bEnd b)

/-- The field on the left half, reflected onto the other half. -/
def reflectLeft (h : SiteOf G → ℝ) (u : SiteOf G) : ℝ :=
  if R.left u then h u else h (R.mirror u)

/-- The field on the right half, reflected onto the other half. -/
def reflectRight (h : SiteOf G → ℝ) (u : SiteOf G) : ℝ :=
  if R.left u then h (R.mirror u) else h u

private abbrev LeftSite := {u : SiteOf G // R.left u = true}

private lemma left_mirror_eq_true_of_false {u : SiteOf G} (hu : R.left u ≠ true) :
    R.left (R.mirror u) = true := by
  rw [R.left_mirror]
  cases h : R.left u
  · rfl
  · exact absurd h hu

private lemma left_mirror_eq_false_of_true {u : SiteOf G} (hu : R.left u = true) :
    R.left (R.mirror u) = false := by
  rw [R.left_mirror, hu]
  rfl

private def configEquiv :
    (LeftSite R → Bool) × (LeftSite R → Bool) ≃ (SiteOf G → Bool) where
  toFun p u :=
    if hu : R.left u = true then p.1 ⟨u, hu⟩
    else p.2 ⟨R.mirror u, left_mirror_eq_true_of_false R hu⟩
  invFun s := (fun u => s u.1, fun u => s (R.mirror u.1))
  left_inv p := by
    refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
    · dsimp only
      rw [dif_pos u.2]
    · dsimp only
      have hm : R.left (R.mirror u.1) ≠ true := by
        rw [left_mirror_eq_false_of_true R u.2]; decide
      rw [dif_neg hm]
      have hsub : (⟨R.mirror (R.mirror u.1), left_mirror_eq_true_of_false R hm⟩ : LeftSite R) = u :=
        Subtype.ext (R.mirror_mirror u.1)
      exact congr_arg p.2 hsub
  right_inv s := by
    funext u
    dsimp only
    by_cases hu : R.left u = true
    · rw [dif_pos hu]
    · rw [dif_neg hu, R.mirror_mirror]

private lemma configEquiv_apply_left (p : (LeftSite R → Bool) × (LeftSite R → Bool))
    (u : LeftSite R) :
    configEquiv R p u.1 = p.1 u := by
  simp only [configEquiv, Equiv.coe_fn_mk, dif_pos u.2]

private lemma configEquiv_apply_right (p : (LeftSite R → Bool) × (LeftSite R → Bool))
    (u : LeftSite R) :
    configEquiv R p (R.mirror u.1) = p.2 u := by
  have hm : R.left (R.mirror u.1) ≠ true := by
    rw [left_mirror_eq_false_of_true R u.2]; decide
  simp only [configEquiv, Equiv.coe_fn_mk, dif_neg hm]
  have hsub : (⟨R.mirror (R.mirror u.1), left_mirror_eq_true_of_false R hm⟩ : LeftSite R) = u :=
    Subtype.ext (R.mirror_mirror u.1)
  exact congr_arg p.2 hsub

private lemma submatrix_spin_left (b : Axis) (u : LeftSite R) :
    (spin b u.1).submatrix (configEquiv R) (configEquiv R) =
      spin b u ⊗ₖ (1 : Op (LeftSite R)) := by
  ext ⟨s₁, s₂⟩ ⟨t₁, t₂⟩
  rw [Matrix.submatrix_apply, kron_apply, Matrix.one_apply]
  have hiff : (∀ v : SiteOf G, v ≠ u.1 → configEquiv R (s₁, s₂) v = configEquiv R (t₁, t₂) v) ↔
      (∀ w : LeftSite R, w ≠ u → s₁ w = t₁ w) ∧ s₂ = t₂ := by
    constructor
    · intro h
      refine ⟨fun w hw => ?_, funext fun w => ?_⟩
      · have := h w.1 (fun hwu => hw (Subtype.ext hwu))
        simpa only [configEquiv_apply_left] using this
      · have hne : R.mirror w.1 ≠ u.1 := fun hmu => by
          have := congr_arg R.left hmu
          rw [left_mirror_eq_false_of_true R w.2, u.2] at this
          cases this
        have := h (R.mirror w.1) hne
        simpa only [configEquiv_apply_right] using this
    · rintro ⟨h₁, h₂⟩ v hv
      by_cases hlv : R.left v = true
      · have hw := h₁ ⟨v, hlv⟩ (fun hwu => hv (congr_arg Subtype.val hwu))
        change configEquiv R (s₁, s₂) (⟨v, hlv⟩ : LeftSite R).1 =
          configEquiv R (t₁, t₂) (⟨v, hlv⟩ : LeftSite R).1
        rw [configEquiv_apply_left, configEquiv_apply_left]
        exact hw
      · let w : LeftSite R := ⟨R.mirror v, left_mirror_eq_true_of_false R hlv⟩
        have hv' : v = R.mirror w.1 := (R.mirror_mirror v).symm
        rw [hv', configEquiv_apply_right, configEquiv_apply_right, h₂]
  by_cases h : (∀ w : LeftSite R, w ≠ u → s₁ w = t₁ w) ∧ s₂ = t₂
  · rw [spin_apply_of b u.1 (hiff.mpr h), spin_apply_of b u h.1, if_pos h.2, mul_one,
      configEquiv_apply_left, configEquiv_apply_left]
  · rw [spin_apply_of_not b u.1 (fun h' => h (hiff.mp h'))]
    by_cases hs₂ : s₂ = t₂
    · have hs₁ : ¬ ∀ w : LeftSite R, w ≠ u → s₁ w = t₁ w := fun h₁ => h ⟨h₁, hs₂⟩
      rw [spin_apply_of_not b u hs₁, zero_mul]
    · rw [if_neg hs₂, mul_zero]

private lemma submatrix_spin_right (b : Axis) (u : LeftSite R) :
    (spin b (R.mirror u.1)).submatrix (configEquiv R) (configEquiv R) =
      (1 : Op (LeftSite R)) ⊗ₖ spin b u := by
  ext ⟨s₁, s₂⟩ ⟨t₁, t₂⟩
  rw [Matrix.submatrix_apply, kron_apply, Matrix.one_apply]
  have hiff : (∀ v : SiteOf G, v ≠ R.mirror u.1 →
        configEquiv R (s₁, s₂) v = configEquiv R (t₁, t₂) v) ↔
      s₁ = t₁ ∧ (∀ w : LeftSite R, w ≠ u → s₂ w = t₂ w) := by
    constructor
    · intro h
      refine ⟨funext fun w => ?_, fun w hw => ?_⟩
      · have hne : w.1 ≠ R.mirror u.1 := fun hwm => by
          have := congr_arg R.left hwm
          rw [w.2, left_mirror_eq_false_of_true R u.2] at this
          cases this
        have := h w.1 hne
        simpa only [configEquiv_apply_left] using this
      · have hne : R.mirror w.1 ≠ R.mirror u.1 := fun hmu => by
          apply hw
          apply Subtype.ext
          have := congr_arg R.mirror hmu
          simpa only [R.mirror_mirror] using this
        have := h (R.mirror w.1) hne
        simpa only [configEquiv_apply_right] using this
    · rintro ⟨h₁, h₂⟩ v hv
      by_cases hlv : R.left v = true
      · change configEquiv R (s₁, s₂) (⟨v, hlv⟩ : LeftSite R).1 =
          configEquiv R (t₁, t₂) (⟨v, hlv⟩ : LeftSite R).1
        rw [configEquiv_apply_left, configEquiv_apply_left, h₁]
      · let w : LeftSite R := ⟨R.mirror v, left_mirror_eq_true_of_false R hlv⟩
        have hw : w ≠ u := fun hwu => by
          apply hv
          have h1 : R.mirror v = u.1 := congr_arg Subtype.val hwu
          rw [← h1, R.mirror_mirror]
        have hv' : v = R.mirror w.1 := (R.mirror_mirror v).symm
        rw [hv', configEquiv_apply_right, configEquiv_apply_right]
        exact h₂ w hw
  by_cases h : s₁ = t₁ ∧ (∀ w : LeftSite R, w ≠ u → s₂ w = t₂ w)
  · rw [spin_apply_of b (R.mirror u.1) (hiff.mpr h), spin_apply_of b u h.2, if_pos h.1, one_mul,
      configEquiv_apply_right, configEquiv_apply_right]
  · rw [spin_apply_of_not b (R.mirror u.1) (fun h' => h (hiff.mp h'))]
    by_cases hs₁ : s₁ = t₁
    · have hs₂ : ¬ ∀ w : LeftSite R, w ≠ u → s₂ w = t₂ w := fun h₂ => h ⟨hs₁, h₂⟩
      rw [spin_apply_of_not b u hs₂, mul_zero]
    · rw [if_neg hs₁, zero_mul]

private def rightUnit :
    Matrix ((LeftSite R → Bool) × (LeftSite R → Bool))
           ((LeftSite R → Bool) × (LeftSite R → Bool)) ℂ :=
  (1 : Op (LeftSite R)) ⊗ₖ flipUnitary (LeftSite R)

private lemma rightUnit_conjTranspose_mul :
    (rightUnit R)ᴴ * rightUnit R = 1 := by
  unfold rightUnit
  rw [kronecker_conjTranspose, kronecker_mul_kronecker, Matrix.conjTranspose_one,
    one_mul, flipUnitary_conjTranspose_mul, kronecker_one_one]

private lemma rightUnit_mul_conjTranspose :
    rightUnit R * (rightUnit R)ᴴ = 1 := by
  unfold rightUnit
  rw [kronecker_conjTranspose, kronecker_mul_kronecker, Matrix.conjTranspose_one,
    one_mul, flipUnitary_mul_conjTranspose, kronecker_one_one]

private def transform (M : Op (SiteOf G)) :
    Matrix ((LeftSite R → Bool) × (LeftSite R → Bool))
           ((LeftSite R → Bool) × (LeftSite R → Bool)) ℂ :=
  (rightUnit R)ᴴ * M.submatrix (configEquiv R) (configEquiv R) * rightUnit R

private lemma groundEnergy_transform (M : Op (SiteOf G)) :
    groundEnergy (transform R M) = groundEnergy M := by
  unfold transform
  rw [groundEnergy_conj (M.submatrix (configEquiv R) (configEquiv R)) (rightUnit R)
      (rightUnit_conjTranspose_mul R),
    groundEnergy_reindex (configEquiv R) M]

private lemma transform_zero : transform R 0 = 0 := by
  unfold transform
  have h0 : (0 : Op (SiteOf G)).submatrix (configEquiv R) (configEquiv R) = 0 := rfl
  rw [h0, mul_zero, zero_mul]

private lemma transform_add (M N : Op (SiteOf G)) :
    transform R (M + N) = transform R M + transform R N := by
  unfold transform
  have hadd : (M + N).submatrix (configEquiv R) (configEquiv R) =
      M.submatrix (configEquiv R) (configEquiv R) +
        N.submatrix (configEquiv R) (configEquiv R) := rfl
  rw [hadd, mul_add, add_mul]

private lemma transform_sub (M N : Op (SiteOf G)) :
    transform R (M - N) = transform R M - transform R N := by
  unfold transform
  have hsub : (M - N).submatrix (configEquiv R) (configEquiv R) =
      M.submatrix (configEquiv R) (configEquiv R) -
        N.submatrix (configEquiv R) (configEquiv R) := rfl
  rw [hsub, mul_sub, sub_mul]

private lemma transform_neg (M : Op (SiteOf G)) :
    transform R (-M) = -transform R M := by
  unfold transform
  have hneg : (-M).submatrix (configEquiv R) (configEquiv R) =
      -(M.submatrix (configEquiv R) (configEquiv R)) := rfl
  rw [hneg, mul_neg, neg_mul]

private lemma transform_smul (c : ℂ) (M : Op (SiteOf G)) :
    transform R (c • M) = c • transform R M := by
  unfold transform
  have hsmul : (c • M).submatrix (configEquiv R) (configEquiv R) =
      c • M.submatrix (configEquiv R) (configEquiv R) := rfl
  rw [hsmul, Matrix.mul_smul, Matrix.smul_mul]

private lemma transform_one : transform R 1 = 1 := by
  unfold transform
  rw [submatrix_one_self, mul_one, rightUnit_conjTranspose_mul]

private lemma transform_one_kron :
    transform R 1 = (1 : Op (LeftSite R)) ⊗ₖ (1 : Op (LeftSite R)) := by
  rw [transform_one, kronecker_one_one]

private lemma transform_mul (M N : Op (SiteOf G)) :
    transform R (M * N) = transform R M * transform R N := by
  unfold transform
  rw [submatrix_mul_self]
  calc
    (rightUnit R)ᴴ * (M.submatrix (configEquiv R) (configEquiv R) *
        N.submatrix (configEquiv R) (configEquiv R)) * rightUnit R
      = (rightUnit R)ᴴ * M.submatrix (configEquiv R) (configEquiv R) *
          (1 * N.submatrix (configEquiv R) (configEquiv R)) * rightUnit R := by
            simp only [one_mul, mul_assoc]
    _ = (rightUnit R)ᴴ * M.submatrix (configEquiv R) (configEquiv R) *
          (rightUnit R * (rightUnit R)ᴴ * N.submatrix (configEquiv R) (configEquiv R)) *
          rightUnit R := by
            rw [rightUnit_mul_conjTranspose]
    _ = ((rightUnit R)ᴴ * M.submatrix (configEquiv R) (configEquiv R) * rightUnit R) *
          ((rightUnit R)ᴴ * N.submatrix (configEquiv R) (configEquiv R) * rightUnit R) := by
            simp only [mul_assoc]

private lemma transform_sum {ι : Type*} (s : Finset ι) (f : ι → Op (SiteOf G)) :
    transform R (∑ i ∈ s, f i) = ∑ i ∈ s, transform R (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, transform_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, transform_add, ih]

private lemma transform_spin_left (b : Axis) (u : LeftSite R) :
    transform R (spin b u.1) = spin b u ⊗ₖ (1 : Op (LeftSite R)) := by
  unfold transform rightUnit
  rw [submatrix_spin_left, kronecker_conjTranspose, kronecker_mul_kronecker,
    kronecker_mul_kronecker, Matrix.conjTranspose_one, one_mul, mul_one, mul_one,
    flipUnitary_conjTranspose_mul]

private lemma transform_spin_right (b : Axis) (u : LeftSite R) :
    transform R (spin b (R.mirror u.1)) = -((1 : Op (LeftSite R)) ⊗ₖ (spin b u).map star) := by
  unfold transform rightUnit
  rw [submatrix_spin_right, kronecker_conjTranspose, kronecker_mul_kronecker,
    kronecker_mul_kronecker, Matrix.conjTranspose_one, one_mul, mul_one,
    flipUnitary_conj_spin, kronecker_neg_right]

private def staggeredLeft (a : Comp) (u : LeftSite R) : Op (LeftSite R) :=
  (sublatticeSign u.1.2 : ℂ) • spin a.axis u

private lemma staggeredLeft_conjTranspose (a : Comp) (u : LeftSite R) :
    (staggeredLeft R a u)ᴴ = staggeredLeft R a u := by
  unfold staggeredLeft
  rw [Matrix.conjTranspose_smul, spin_conjTranspose]
  simp [Complex.star_def]

private lemma transform_staggered_left (a : Comp) (u : LeftSite R) :
    transform R (staggered a u.1) = staggeredLeft R a u ⊗ₖ (1 : Op (LeftSite R)) := by
  unfold staggered staggeredLeft
  rw [transform_smul, transform_spin_left, kronecker_smul_left]

private lemma transform_staggered_right (a : Comp) (u : LeftSite R) :
    transform R (staggered a (R.mirror u.1)) =
      (1 : Op (LeftSite R)) ⊗ₖ (staggeredLeft R a u).map star := by
  unfold staggered staggeredLeft
  rw [R.mirror_snd, sublatticeSign_not, Complex.ofReal_neg, neg_smul, transform_neg,
    transform_smul, transform_spin_right, smul_neg, neg_neg, ← kronecker_smul_right,
    ← map_star_ofReal_smul]

private def leftField (h : SiteOf G → ℝ) : LeftSite R → ℝ :=
  fun u => h u.1

private def rightField (h : SiteOf G → ℝ) : LeftSite R → ℝ :=
  fun u => h (R.mirror u.1)

private def leftFieldBondTerm (Δ : ℝ) (a : Comp) (f : LeftSite R → ℝ)
    (u v : LeftSite R) : Op (LeftSite R) :=
  bondTerm Δ u v
    - ((a.coupling Δ * (f u - f v) : ℝ) : ℂ) • (staggeredLeft R a u - staggeredLeft R a v)
    + ((a.coupling Δ / 2 * (f u - f v) ^ 2 : ℝ) : ℂ) • 1

private lemma leftFieldBondTerm_conjTranspose (Δ : ℝ) (a : Comp) (f : LeftSite R → ℝ)
    {u v : LeftSite R} (huv : u ≠ v) :
    (leftFieldBondTerm R Δ a f u v)ᴴ = leftFieldBondTerm R Δ a f u v := by
  unfold leftFieldBondTerm bondTerm
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_one, spin_conjTranspose,
    staggeredLeft_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  rw [spin_commute (a := .X) (b := .X) huv.symm,
    spin_commute (a := .Y) (b := .Y) huv.symm,
    spin_commute (a := .Z) (b := .Z) huv.symm]

private lemma transform_fieldBondTerm_left (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ)
    (u v : LeftSite R) :
    transform R (fieldBondTerm Δ a h u.1 v.1) =
      leftFieldBondTerm R Δ a (leftField R h) u v ⊗ₖ (1 : Op (LeftSite R)) := by
  unfold fieldBondTerm leftFieldBondTerm bondTerm leftField
  simp only [transform_add, transform_sub, transform_smul, transform_mul, transform_one_kron,
    transform_spin_left, transform_staggered_left, kronecker_mul_kronecker, one_mul,
    kronecker_add_left, kronecker_sub_left, kronecker_smul_left]

private lemma transform_fieldBondTerm_right (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ)
    (u v : LeftSite R) :
    transform R (fieldBondTerm Δ a h (R.mirror u.1) (R.mirror v.1)) =
      (1 : Op (LeftSite R)) ⊗ₖ (leftFieldBondTerm R Δ a (rightField R h) u v).map star := by
  unfold fieldBondTerm leftFieldBondTerm bondTerm rightField
  simp only [transform_add, transform_sub, transform_smul, transform_mul, transform_one_kron,
    transform_spin_right, transform_staggered_right, neg_mul, mul_neg, neg_neg,
    kronecker_mul_kronecker, one_mul, map_star_add, map_star_sub, map_star_ofReal_smul,
    map_star_mul, map_star_one, kronecker_add_right, kronecker_sub_right, kronecker_smul_right]

private def crossHalfTerm (Δ : ℝ) (a : Comp) (f : LeftSite R → ℝ)
    (u : LeftSite R) : Op (LeftSite R) :=
  ((a.coupling Δ / 2 : ℝ) : ℂ) • (staggeredLeft R a u - (f u : ℂ) • 1) ^ 2
    - ((a.coupling Δ / 8 : ℝ) : ℂ) • 1

private lemma crossHalfTerm_conjTranspose (Δ : ℝ) (a : Comp) (f : LeftSite R → ℝ)
    (u : LeftSite R) :
    (crossHalfTerm R Δ a f u)ᴴ = crossHalfTerm R Δ a f u := by
  unfold crossHalfTerm
  rw [sq]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_one, staggeredLeft_conjTranspose, Complex.star_def, Complex.conj_ofReal]

private lemma crossHalfTerm_kron_left (Δ : ℝ) (a : Comp) (f : LeftSite R → ℝ)
    (u : LeftSite R) :
    crossHalfTerm R Δ a f u ⊗ₖ (1 : Op (LeftSite R)) =
      ((a.coupling Δ / 2 : ℝ) : ℂ) •
          (((staggeredLeft R a u - (f u : ℂ) • 1) ^ 2) ⊗ₖ (1 : Op (LeftSite R)))
        - ((a.coupling Δ / 8 : ℝ) : ℂ) • ((1 : Op (LeftSite R)) ⊗ₖ (1 : Op (LeftSite R))) := by
  unfold crossHalfTerm
  rw [kronecker_sub_left, kronecker_smul_left, kronecker_smul_left]

private lemma crossHalfTerm_kron_right (Δ : ℝ) (a : Comp) (f : LeftSite R → ℝ)
    (u : LeftSite R) :
    (1 : Op (LeftSite R)) ⊗ₖ (crossHalfTerm R Δ a f u).map star =
      ((a.coupling Δ / 2 : ℝ) : ℂ) •
          ((1 : Op (LeftSite R)) ⊗ₖ ((staggeredLeft R a u - (f u : ℂ) • 1) ^ 2).map star)
        - ((a.coupling Δ / 8 : ℝ) : ℂ) • ((1 : Op (LeftSite R)) ⊗ₖ (1 : Op (LeftSite R))) := by
  unfold crossHalfTerm
  rw [map_star_sub, map_star_ofReal_smul, map_star_ofReal_smul, map_star_one,
    kronecker_sub_right, kronecker_smul_right, kronecker_smul_right]

private def leftBonds : Finset β :=
  Finset.univ.filter fun b => R.left (R.aEnd b) = true ∧ R.left (R.bEnd b) = true

private def rightBonds : Finset β :=
  Finset.univ.filter fun b => R.left (R.aEnd b) = false ∧ R.left (R.bEnd b) = false

private def crossBonds : Finset β :=
  Finset.univ.filter fun b => R.left (R.aEnd b) ≠ R.left (R.bEnd b)

private def mirrorBondEquiv : β ≃ β where
  toFun := R.mirrorBond
  invFun := R.mirrorBond
  left_inv := R.mirrorBond_mirrorBond
  right_inv := R.mirrorBond_mirrorBond

private lemma sum_bonds_split {M : Type*} [AddCommMonoid M] (F : β → M) :
    (∑ b : β, F b) =
      (∑ b ∈ leftBonds R, F b) + (∑ b ∈ rightBonds R, F b) + (∑ b ∈ crossBonds R, F b) := by
  have h1 :
      (∑ b ∈ Finset.univ.filter (fun b => R.left (R.aEnd b) = R.left (R.bEnd b)), F b)
        + (∑ b ∈ crossBonds R, F b) = ∑ b : β, F b := by
    simpa only [crossBonds] using
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset β)
        (fun b => R.left (R.aEnd b) = R.left (R.bEnd b)) F
  have h2 :
      (∑ b ∈ (Finset.univ.filter (fun b => R.left (R.aEnd b) = R.left (R.bEnd b))).filter
          (fun b => R.left (R.aEnd b) = true), F b)
        + (∑ b ∈ (Finset.univ.filter (fun b => R.left (R.aEnd b) = R.left (R.bEnd b))).filter
          (fun b => ¬ R.left (R.aEnd b) = true), F b) =
      ∑ b ∈ Finset.univ.filter (fun b => R.left (R.aEnd b) = R.left (R.bEnd b)), F b :=
    Finset.sum_filter_add_sum_filter_not _ (fun b => R.left (R.aEnd b) = true) F
  have hL :
      (Finset.univ.filter (fun b => R.left (R.aEnd b) = R.left (R.bEnd b))).filter
        (fun b => R.left (R.aEnd b) = true) = leftBonds R := by
    ext b
    simp only [leftBonds, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hab, ha⟩; exact ⟨ha, hab.symm.trans ha⟩
    · rintro ⟨ha, hb⟩; exact ⟨ha.trans hb.symm, ha⟩
  have hR :
      (Finset.univ.filter (fun b => R.left (R.aEnd b) = R.left (R.bEnd b))).filter
        (fun b => ¬ R.left (R.aEnd b) = true) = rightBonds R := by
    ext b
    simp only [rightBonds, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hab, ha⟩
      cases ha' : R.left (R.aEnd b)
      · exact ⟨rfl, hab.symm.trans ha'⟩
      · exact absurd ha' ha
    · rintro ⟨ha, hb⟩
      exact ⟨ha.trans hb.symm, by rw [ha]; decide⟩
  rw [← h1, ← h2, hL, hR]

private lemma sum_rightBonds_eq {M : Type*} [AddCommMonoid M] (F : β → M) :
    ∑ b ∈ rightBonds R, F b = ∑ b ∈ leftBonds R, F (R.mirrorBond b) := by
  symm
  refine Finset.sum_equiv (mirrorBondEquiv R) (fun b => ?_) (fun _ _ => rfl)
  simp only [leftBonds, rightBonds, mirrorBondEquiv, Equiv.coe_fn_mk,
    Finset.mem_filter, Finset.mem_univ, true_and,
    R.aEnd_mirrorBond, R.bEnd_mirrorBond, R.left_mirror]
  cases R.left (R.aEnd b) <;> cases R.left (R.bEnd b) <;> decide

private lemma bEnd_eq_mirror_aEnd_of_cross {b : β} (hb : b ∈ crossBonds R) :
    R.bEnd b = R.mirror (R.aEnd b) := by
  simp only [crossBonds, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact (R.inside_or_crossing b).resolve_left hb

private def crossLeft (b : crossBonds R) : LeftSite R :=
  if h : R.left (R.aEnd b.1) = true then ⟨R.aEnd b.1, h⟩
  else ⟨R.bEnd b.1, by
    rw [bEnd_eq_mirror_aEnd_of_cross R b.2]
    exact left_mirror_eq_true_of_false R h⟩

private lemma fieldBondTerm_eq_of_cross (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ)
    (b : crossBonds R) :
    fieldBondTerm Δ a h (R.aEnd b.1) (R.bEnd b.1) =
      fieldBondTerm Δ a h (crossLeft R b).1 (R.mirror (crossLeft R b).1) := by
  have hcross := bEnd_eq_mirror_aEnd_of_cross R b.2
  unfold crossLeft
  by_cases ha : R.left (R.aEnd b.1) = true
  · simp only [dif_pos ha, hcross]
  · simp only [dif_neg ha]
    have hne : R.aEnd b.1 ≠ R.bEnd b.1 := by
      intro heq
      have := congr_arg Prod.snd heq
      rw [R.aEnd_snd, R.bEnd_snd] at this
      cases this
    have hm : R.mirror (R.bEnd b.1) = R.aEnd b.1 := by
      rw [hcross, R.mirror_mirror]
    rw [fieldBondTerm_symm Δ a h hne, hm]

private lemma fieldBondTerm_cross_decomp (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ)
    (u : LeftSite R) :
    fieldBondTerm Δ a h u.1 (R.mirror u.1) =
      (match a with
        | .X => spin .Y u.1 * spin .Y (R.mirror u.1)
            + (Δ : ℂ) • (spin .Z u.1 * spin .Z (R.mirror u.1))
        | .Z => spin .X u.1 * spin .X (R.mirror u.1)
            + spin .Y u.1 * spin .Y (R.mirror u.1))
      + ((a.coupling Δ / 2 : ℝ) : ℂ) • (staggered a u.1 - (h u.1 : ℂ) • 1) ^ 2
      + ((a.coupling Δ / 2 : ℝ) : ℂ) •
          (staggered a (R.mirror u.1) - (h (R.mirror u.1) : ℂ) • 1) ^ 2
      - (a.coupling Δ : ℂ) • ((staggered a u.1 - (h u.1 : ℂ) • 1) *
          (staggered a (R.mirror u.1) - (h (R.mirror u.1) : ℂ) • 1))
      - ((a.coupling Δ / 8 : ℝ) : ℂ) • 1
      - ((a.coupling Δ / 8 : ℝ) : ℂ) • 1 := by
  have hτ₁ : staggered a u.1 * staggered a u.1 = (1 / 4 : ℂ) • (1 : Op (SiteOf G)) := by
    unfold staggered
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      sublatticeSign_mul_self, Complex.ofReal_one, one_smul, spin_mul_self]
  have hτ₂ : staggered a (R.mirror u.1) * staggered a (R.mirror u.1) =
      (1 / 4 : ℂ) • (1 : Op (SiteOf G)) := by
    unfold staggered
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      sublatticeSign_mul_self, Complex.ofReal_one, one_smul, spin_mul_self]
  have hτ₁₂ : staggered a u.1 * staggered a (R.mirror u.1) =
      -(spin a.axis u.1 * spin a.axis (R.mirror u.1)) := by
    unfold staggered
    rw [R.mirror_snd, sublatticeSign_not, Complex.ofReal_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_neg, ← Complex.ofReal_mul, sublatticeSign_mul_self, Complex.ofReal_one,
      neg_smul, one_smul]
  have hsq₁ : (staggered a u.1 - (h u.1 : ℂ) • (1 : Op (SiteOf G))) ^ 2 =
      (1 / 4 : ℂ) • 1 - (h u.1 : ℂ) • staggered a u.1 - (h u.1 : ℂ) • staggered a u.1
        + ((h u.1 : ℂ) * (h u.1 : ℂ)) • 1 := by
    simp only [sq, sub_mul, mul_sub, hτ₁, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
      smul_smul]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsq₂ : (staggered a (R.mirror u.1) - (h (R.mirror u.1) : ℂ) • (1 : Op (SiteOf G))) ^ 2 =
      (1 / 4 : ℂ) • 1 - (h (R.mirror u.1) : ℂ) • staggered a (R.mirror u.1)
        - (h (R.mirror u.1) : ℂ) • staggered a (R.mirror u.1)
        + ((h (R.mirror u.1) : ℂ) * (h (R.mirror u.1) : ℂ)) • 1 := by
    simp only [sq, sub_mul, mul_sub, hτ₂, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
      smul_smul]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hprod : (staggered a u.1 - (h u.1 : ℂ) • (1 : Op (SiteOf G))) *
      (staggered a (R.mirror u.1) - (h (R.mirror u.1) : ℂ) • (1 : Op (SiteOf G))) =
      -(spin a.axis u.1 * spin a.axis (R.mirror u.1))
        - (h (R.mirror u.1) : ℂ) • staggered a u.1
        - (h u.1 : ℂ) • staggered a (R.mirror u.1)
        + ((h u.1 : ℂ) * (h (R.mirror u.1) : ℂ)) • 1 := by
    simp only [sub_mul, mul_sub, hτ₁₂, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
      smul_smul]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsq₁, hsq₂, hprod]
  cases a <;>
  · ext s t
    simp only [fieldBondTerm, bondTerm, Comp.axis, Comp.coupling,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

private def crossWeight (Δ : ℝ) (a : Comp) (i : crossBonds R × Fin 3) : ℝ :=
  match i.2.val with
  | 0 => a.coupling Δ
  | 1 => 1
  | _ => match a with | .X => Δ | .Z => 1

private lemma crossWeight_zero (Δ : ℝ) (a : Comp) (b : crossBonds R) :
    crossWeight R Δ a (b, 0) = a.coupling Δ := rfl

private lemma crossWeight_one (Δ : ℝ) (a : Comp) (b : crossBonds R) :
    crossWeight R Δ a (b, 1) = 1 := rfl

private lemma crossWeight_two (Δ : ℝ) (a : Comp) (b : crossBonds R) :
    crossWeight R Δ a (b, 2) = match a with | .X => Δ | .Z => 1 := rfl

private def crossOp (a : Comp) (f : LeftSite R → ℝ)
    (i : crossBonds R × Fin 3) : Op (LeftSite R) :=
  match i.2.val with
  | 0 => staggeredLeft R a (crossLeft R i.1) - (f (crossLeft R i.1) : ℂ) • 1
  | 1 => match a with
      | .X => spin .Y (crossLeft R i.1)
      | .Z => spin .X (crossLeft R i.1)
  | _ => match a with
      | .X => spin .Z (crossLeft R i.1)
      | .Z => spin .Y (crossLeft R i.1)

private lemma crossOp_zero (a : Comp) (f : LeftSite R → ℝ) (b : crossBonds R) :
    crossOp R a f (b, 0) = staggeredLeft R a (crossLeft R b) - (f (crossLeft R b) : ℂ) • 1 := rfl

private lemma crossOp_one (a : Comp) (f : LeftSite R → ℝ) (b : crossBonds R) :
    crossOp R a f (b, 1) = match a with
      | .X => spin .Y (crossLeft R b)
      | .Z => spin .X (crossLeft R b) := rfl

private lemma crossOp_two (a : Comp) (f : LeftSite R → ℝ) (b : crossBonds R) :
    crossOp R a f (b, 2) = match a with
      | .X => spin .Z (crossLeft R b)
      | .Z => spin .Y (crossLeft R b) := rfl

private def halfOp (Δ : ℝ) (a : Comp) (f : LeftSite R → ℝ) : Op (LeftSite R) :=
  -((∑ b : leftBonds R,
      leftFieldBondTerm R Δ a f
        ⟨R.aEnd b.1, (Finset.mem_filter.mp b.2).2.1⟩
        ⟨R.bEnd b.1, (Finset.mem_filter.mp b.2).2.2⟩)
    + (∑ b : crossBonds R,
      crossHalfTerm R Δ a f (crossLeft R b)))

private lemma halfOp_isHermitian (Δ : ℝ) (a : Comp) (f : LeftSite R → ℝ) :
    (halfOp R Δ a f).IsHermitian := by
  show (halfOp R Δ a f)ᴴ = halfOp R Δ a f
  unfold halfOp
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_add, conjTranspose_sum, conjTranspose_sum]
  have h1 : (∑ b : leftBonds R,
      (leftFieldBondTerm R Δ a f
        ⟨R.aEnd b.1, (Finset.mem_filter.mp b.2).2.1⟩
        ⟨R.bEnd b.1, (Finset.mem_filter.mp b.2).2.2⟩)ᴴ) =
      ∑ b : leftBonds R,
        leftFieldBondTerm R Δ a f
          ⟨R.aEnd b.1, (Finset.mem_filter.mp b.2).2.1⟩
          ⟨R.bEnd b.1, (Finset.mem_filter.mp b.2).2.2⟩ := by
    refine Finset.sum_congr rfl fun b _ => ?_
    apply leftFieldBondTerm_conjTranspose
    intro heq
    have h1 : R.aEnd b.1 = R.bEnd b.1 := congr_arg Subtype.val heq
    have h2 := congr_arg Prod.snd h1
    rw [R.aEnd_snd, R.bEnd_snd] at h2
    cases h2
  have h2 : (∑ b : crossBonds R, (crossHalfTerm R Δ a f (crossLeft R b))ᴴ) =
      ∑ b : crossBonds R, crossHalfTerm R Δ a f (crossLeft R b) :=
    Finset.sum_congr rfl fun b _ => crossHalfTerm_conjTranspose R Δ a f (crossLeft R b)
  rw [h1, h2]

private lemma transform_fieldBondTerm_cross (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ)
    (b : crossBonds R) :
    transform R (fieldBondTerm Δ a h (R.aEnd b.1) (R.bEnd b.1)) =
      crossHalfTerm R Δ a (leftField R h) (crossLeft R b) ⊗ₖ (1 : Op (LeftSite R))
      + (1 : Op (LeftSite R)) ⊗ₖ (crossHalfTerm R Δ a (rightField R h) (crossLeft R b)).map star
      - ∑ k : Fin 3, (crossWeight R Δ a (b, k) : ℂ) •
          (crossOp R a (leftField R h) (b, k) ⊗ₖ (crossOp R a (rightField R h) (b, k)).map star) := by
  let u : LeftSite R := crossLeft R b
  have hT₁ : transform R (staggered a u.1 - (h u.1 : ℂ) • (1 : Op (SiteOf G))) =
      (staggeredLeft R a u - (leftField R h u : ℂ) • (1 : Op (LeftSite R))) ⊗ₖ
        (1 : Op (LeftSite R)) := by
    rw [transform_sub, transform_staggered_left, transform_smul, transform_one_kron]
    simp only [leftField, kronecker_sub_left, kronecker_smul_left]
  have hT₂ :
      transform R (staggered a (R.mirror u.1) - (h (R.mirror u.1) : ℂ) • (1 : Op (SiteOf G))) =
      (1 : Op (LeftSite R)) ⊗ₖ
        (staggeredLeft R a u - (rightField R h u : ℂ) • (1 : Op (LeftSite R))).map star := by
    rw [transform_sub, transform_staggered_right, transform_smul, transform_one_kron]
    simp only [rightField, map_star_sub, map_star_ofReal_smul, map_star_one,
      kronecker_sub_right, kronecker_smul_right]
  have hT₁sq : transform R ((staggered a u.1 - (h u.1 : ℂ) • (1 : Op (SiteOf G))) ^ 2) =
      ((staggeredLeft R a u - (leftField R h u : ℂ) • (1 : Op (LeftSite R))) ^ 2) ⊗ₖ
        (1 : Op (LeftSite R)) := by
    rw [sq, sq, transform_mul, hT₁, kronecker_mul_kronecker, one_mul]
  have hT₂sq :
      transform R ((staggered a (R.mirror u.1) - (h (R.mirror u.1) : ℂ) • (1 : Op (SiteOf G))) ^ 2) =
      (1 : Op (LeftSite R)) ⊗ₖ
        ((staggeredLeft R a u - (rightField R h u : ℂ) • (1 : Op (LeftSite R))) ^ 2).map star := by
    rw [sq, sq, transform_mul, hT₂, kronecker_mul_kronecker, one_mul, map_star_mul]
  have hT₁₂ : transform R ((staggered a u.1 - (h u.1 : ℂ) • (1 : Op (SiteOf G))) *
      (staggered a (R.mirror u.1) - (h (R.mirror u.1) : ℂ) • (1 : Op (SiteOf G)))) =
      (staggeredLeft R a u - (leftField R h u : ℂ) • (1 : Op (LeftSite R))) ⊗ₖ
        (staggeredLeft R a u - (rightField R h u : ℂ) • (1 : Op (LeftSite R))).map star := by
    rw [transform_mul, hT₁, hT₂, kronecker_mul_kronecker, mul_one, one_mul]
  have hspin : ∀ (w : LeftSite R) (ν : Axis),
      transform R (spin ν w.1 * spin ν (R.mirror w.1)) =
        -(spin ν w ⊗ₖ (spin ν w).map star) := fun w ν => by
    rw [transform_mul, transform_spin_left, transform_spin_right, mul_neg,
      kronecker_mul_kronecker, mul_one, one_mul]
  rw [fieldBondTerm_eq_of_cross R Δ a h b]
  change transform R (fieldBondTerm Δ a h u.1 (R.mirror u.1)) = _
  rw [fieldBondTerm_cross_decomp R Δ a h u, Fin.sum_univ_three,
    crossHalfTerm_kron_left, crossHalfTerm_kron_right,
    crossWeight_zero, crossWeight_one, crossWeight_two,
    crossOp_zero, crossOp_one, crossOp_two]
  simp only [transform_sub, transform_add, transform_smul, hT₁sq, hT₂sq, hT₁₂, transform_one_kron]
  cases a
  · dsimp only
    rw [transform_add, transform_smul, hspin (crossLeft R b) .Y, hspin (crossLeft R b) .Z, smul_neg]
    simp only [Comp.coupling, Complex.ofReal_one, one_smul]
    exact cross_rearrange _ _ _ _ _ _
  · dsimp only
    rw [transform_add, hspin (crossLeft R b) .X, hspin (crossLeft R b) .Y]
    simp only [Comp.coupling, Complex.ofReal_one, one_smul]
    exact cross_rearrange _ _ _ _ _ _

private lemma transform_hamiltonian (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ) :
    transform R (R.hamiltonian Δ a h) =
      -twoHalves (crossWeight R Δ a)
        (halfOp R Δ a (leftField R h)) (crossOp R a (leftField R h))
        (halfOp R Δ a (rightField R h)) (crossOp R a (rightField R h)) := by
  let F : β → Op (SiteOf G) := fun b => fieldBondTerm Δ a h (R.aEnd b) (R.bEnd b)
  have hH : R.hamiltonian Δ a h =
      (∑ b ∈ leftBonds R, F b) + (∑ b ∈ leftBonds R, F (R.mirrorBond b))
        + (∑ b ∈ crossBonds R, F b) := by
    change ∑ b : β, F b = _
    rw [sum_bonds_split R F, sum_rightBonds_eq R F]
  rw [hH, transform_add, transform_add, transform_sum, transform_sum, transform_sum]
  have hLeft :
      (∑ b ∈ leftBonds R, transform R (F b)) =
        (∑ b : leftBonds R,
          leftFieldBondTerm R Δ a (leftField R h)
            ⟨R.aEnd b.1, (Finset.mem_filter.mp b.2).2.1⟩
            ⟨R.bEnd b.1, (Finset.mem_filter.mp b.2).2.2⟩) ⊗ₖ (1 : Op (LeftSite R)) := by
    rw [← Finset.sum_coe_sort (leftBonds R), kronecker_sum_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact transform_fieldBondTerm_left R Δ a h
      ⟨R.aEnd b.1, (Finset.mem_filter.mp b.2).2.1⟩
      ⟨R.bEnd b.1, (Finset.mem_filter.mp b.2).2.2⟩
  have hRight :
      (∑ b ∈ leftBonds R, transform R (F (R.mirrorBond b))) =
        (1 : Op (LeftSite R)) ⊗ₖ
          (∑ b : leftBonds R,
            leftFieldBondTerm R Δ a (rightField R h)
              ⟨R.aEnd b.1, (Finset.mem_filter.mp b.2).2.1⟩
              ⟨R.bEnd b.1, (Finset.mem_filter.mp b.2).2.2⟩).map star := by
    rw [← Finset.sum_coe_sort (leftBonds R), map_star_sum, kronecker_sum_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [F]
    rw [R.aEnd_mirrorBond, R.bEnd_mirrorBond]
    have hne : R.mirror (R.bEnd b.1) ≠ R.mirror (R.aEnd b.1) := by
      intro heq
      have h1 := congr_arg R.mirror heq
      rw [R.mirror_mirror, R.mirror_mirror] at h1
      have h2 := congr_arg Prod.snd h1
      rw [R.bEnd_snd, R.aEnd_snd] at h2
      cases h2
    rw [fieldBondTerm_symm Δ a h hne]
    exact transform_fieldBondTerm_right R Δ a h
      ⟨R.aEnd b.1, (Finset.mem_filter.mp b.2).2.1⟩
      ⟨R.bEnd b.1, (Finset.mem_filter.mp b.2).2.2⟩
  have hCross :
      (∑ b ∈ crossBonds R, transform R (F b)) =
        (∑ b : crossBonds R, crossHalfTerm R Δ a (leftField R h) (crossLeft R b)) ⊗ₖ
            (1 : Op (LeftSite R))
        + (1 : Op (LeftSite R)) ⊗ₖ
            (∑ b : crossBonds R, crossHalfTerm R Δ a (rightField R h) (crossLeft R b)).map star
        - ∑ i : crossBonds R × Fin 3, (crossWeight R Δ a i : ℂ) •
            (crossOp R a (leftField R h) i ⊗ₖ (crossOp R a (rightField R h) i).map star) := by
    rw [← Finset.sum_coe_sort (crossBonds R), kronecker_sum_left, map_star_sum,
      kronecker_sum_right, Fintype.sum_prod_type, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact transform_fieldBondTerm_cross R Δ a h b
  rw [hLeft, hRight, hCross]
  unfold twoHalves halfOp
  simp only [kronecker_neg_left, map_star_neg, kronecker_neg_right,
    kronecker_add_left, map_star_add, kronecker_add_right]
  exact twoHalves_rearrange _ _ _ _ _

/-- **Reflection positivity**: the reflected fields have on average at most the energy of `h`. -/
theorem groundEnergy_reflect_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (a : Comp) (h : SiteOf G → ℝ) :
    groundEnergy (R.hamiltonian Δ a (R.reflectLeft h))
        + groundEnergy (R.hamiltonian Δ a (R.reflectRight h))
      ≤ 2 * groundEnergy (R.hamiltonian Δ a h) := by
  have hL : leftField R (R.reflectLeft h) = leftField R h := by
    funext u
    simp [leftField, reflectLeft, u.2]
  have hLR : rightField R (R.reflectLeft h) = leftField R h := by
    funext u
    simp [rightField, leftField, reflectLeft, left_mirror_eq_false_of_true R u.2, R.mirror_mirror]
  have hRL : leftField R (R.reflectRight h) = rightField R h := by
    funext u
    simp [leftField, rightField, reflectRight, u.2]
  have hR : rightField R (R.reflectRight h) = rightField R h := by
    funext u
    simp [rightField, reflectRight, left_mirror_eq_false_of_true R u.2]
  have hc : ∀ i : crossBonds R × Fin 3, 0 ≤ crossWeight R Δ a i := by
    rintro ⟨b, ⟨k, hk⟩⟩
    match k, hk with
    | 0, _ => cases a <;> simp [crossWeight, Comp.coupling, hΔ]
    | 1, _ => simp [crossWeight]
    | 2, _ => cases a <;> simp [crossWeight, hΔ]
    | _ + 3, hk => exact absurd hk (by omega)
  rw [← groundEnergy_transform R (R.hamiltonian Δ a (R.reflectLeft h)),
    ← groundEnergy_transform R (R.hamiltonian Δ a (R.reflectRight h)),
    ← groundEnergy_transform R (R.hamiltonian Δ a h),
    transform_hamiltonian, transform_hamiltonian, transform_hamiltonian,
    hL, hLR, hRL, hR]
  exact groundEnergy_twoHalves_ge (crossWeight R Δ a) hc
    (halfOp R Δ a (leftField R h)) (halfOp R Δ a (rightField R h))
    (halfOp_isHermitian R Δ a (leftField R h)) (halfOp_isHermitian R Δ a (rightField R h))
    (crossOp R a (leftField R h)) (crossOp R a (rightField R h))

end ReflectedBonds

end HoneycombXXZ
