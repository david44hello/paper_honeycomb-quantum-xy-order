-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.FirstMoment

/-!
# Anderson's bound for a site and its three neighbours
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

private def starConfigEquiv :
    (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun s := (s 0, s 1, s 2, s 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv s := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c, d⟩
    rfl

private theorem star_sum_config {M : Type*} [AddCommMonoid M]
    (f : (Fin 4 → Bool) → M) :
    (∑ s, f s) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        f ![a, b, c, d] := by
  simpa [Fintype.sum_prod_type, starConfigEquiv] using
    (Fintype.sum_equiv starConfigEquiv f
      (fun p => f (starConfigEquiv.symm p))
      (fun s => by simp))

private theorem star_config_eta (s : Fin 4 → Bool) :
    s = ![s 0, s 1, s 2, s 3] := by
  funext i
  fin_cases i <;> rfl

private theorem star_sum_fin3 {M : Type*} [AddCommMonoid M]
    (f : Fin 3 → M) :
    (∑ i, f i) = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

/- Compute a bond on two sites before embedding it into the four-site system. -/

private def starPairConfigEquiv :
    (Fin 2 → Bool) ≃ Bool × Bool where
  toFun s := (s 0, s 1)
  invFun p := ![p.1, p.2]
  left_inv s := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

private theorem star_pair_sum_config {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → Bool) → M) :
    (∑ s, f s) = ∑ a : Bool, ∑ b : Bool, f ![a, b] := by
  simpa [Fintype.sum_prod_type, starPairConfigEquiv] using
    (Fintype.sum_equiv starPairConfigEquiv f
      (fun p => f (starPairConfigEquiv.symm p))
      (fun s => by simp))

private theorem star_pair_config_eta (s : Fin 2 → Bool) :
    s = ![s 0, s 1] := by
  funext i
  fin_cases i <;> rfl

open Classical in
private def starPair : Op (Fin 2) := fun s t =>
  if s = t then
    if s 0 = s 1 then (1 / 4 : ℂ) else -(1 / 4 : ℂ)
  else
    if s 0 = t 1 ∧ s 1 = t 0 then (1 / 2 : ℂ) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem star_pair_identity :
    spin .X (0 : Fin 2) * spin .X (1 : Fin 2) +
      spin .Y (0 : Fin 2) * spin .Y (1 : Fin 2) +
      spin .Z (0 : Fin 2) * spin .Z (1 : Fin 2) = starPair := by
  classical
  apply Matrix.ext
  intro s t
  rw [star_pair_config_eta s, star_pair_config_eta t]
  cases hs0 : s 0 <;>
    cases hs1 : s 1 <;>
    cases ht0 : t 0 <;>
    cases ht1 : t 1 <;>
    norm_num [starPair, spin, embed, spinMatrix,
      Matrix.mul_apply, Matrix.one_apply,
      star_pair_sum_config, Fin.sum_univ_succ, Fintype.sum_bool,
      Fin.forall_fin_succ, Fin.exists_fin_succ,
      Set.mem_range, Function.comp_def, funext_iff,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im,
      hs0, hs1, ht0, ht1]

private def starPairSites (j : Fin 3) : Fin 2 ↪ Fin 4 where
  toFun := ![0, j.succ]
  inj' := by
    intro i k hik
    fin_cases j <;> fin_cases i <;> fin_cases k <;> simp_all

private theorem star_pair_embed (j : Fin 3) :
    embed (starPairSites j) starPair =
      spin .X (0 : Fin 4) * spin .X j.succ +
        spin .Y (0 : Fin 4) * spin .Y j.succ +
        spin .Z (0 : Fin 4) * spin .Z j.succ := by
  rw [← star_pair_identity]
  simp only [embed_add, embed_mul (starPairSites j).injective,
    embed_spin (starPairSites j).injective]
  rfl

private theorem star_sum_pairs :
    (∑ a : Fin 3, ∑ j : Fin 3,
      spin (![Axis.X, Axis.Y, Axis.Z] a) (0 : Fin 4) *
        spin (![Axis.X, Axis.Y, Axis.Z] a) j.succ) =
      ∑ j : Fin 3, embed (starPairSites j) starPair := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simpa [star_sum_fin3] using (star_pair_embed j).symm

open Classical in
/--
A Gram factor for the shifted four-spin operator.

The factor `(1 + I) / 2` has squared absolute value `1 / 2`.
The rows encode the two constant configurations, the one- and three-spin
blocks, and the six edges in the two-spin block.
-/
private def starGram : Op (Fin 4) := fun s t =>
  let e : Bool → Bool → Bool → Bool → ℂ :=
    fun a b c d => if t = ![a, b, c, d] then 1 else 0
  ((1 + Complex.I) / 2 : ℂ) *
    match s 0, s 1, s 2, s 3 with
    | false, false, false, false =>
        2 * e false false false false
    | false, false, false, true =>
        2 * e true true true true
    | false, false, true, false =>
        e true false false false + e false true false false +
          e false false true false + e false false false true
    | false, false, true, true =>
        e false true false false - e false false true false
    | false, true, false, false =>
        e false false true false - e false false false true
    | false, true, false, true =>
        e false false false true - e false true false false
    | false, true, true, false =>
        e false true true true + e true false true true +
          e true true false true + e true true true false
    | false, true, true, true =>
        e true false true true - e true true false true
    | true, false, false, false =>
        e true true false true - e true true true false
    | true, false, false, true =>
        e true true true false - e true false true true
    | true, false, true, false =>
        e true true false false + e false true false true
    | true, false, true, true =>
        e true true false false + e false true true false
    | true, true, false, false =>
        e true false true false + e false false true true
    | true, true, false, true =>
        e true false true false + e false true true false
    | true, true, true, false =>
        e true false false true + e false false true true
    | true, true, true, true =>
        e true false false true + e false true false true

/-!
The large finite certificate is checked over the integers. Complex arithmetic
is needed only for the two-site formula and for the common Gram-factor scalar.
-/

private def starPairInt :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℤ := fun s t =>
  if s = t then
    if s 0 = s 1 then 1 else -1
  else
    if s 0 = t 1 ∧ s 1 = t 0 then 2 else 0

private def starBondInt (j : Fin 3) :
    Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℤ := fun s t =>
  if ∀ v : Fin 4,
      (∀ w : Fin 2, starPairSites j w ≠ v) → s v = t v then
    starPairInt (s ∘ starPairSites j) (t ∘ starPairSites j)
  else 0

private def starGramInt :
    Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℤ := fun s t =>
  let e : Bool → Bool → Bool → Bool → ℤ :=
    fun a b c d => if t = ![a, b, c, d] then 1 else 0
  match s 0, s 1, s 2, s 3 with
  | false, false, false, false =>
      2 * e false false false false
  | false, false, false, true =>
      2 * e true true true true
  | false, false, true, false =>
      e true false false false + e false true false false +
        e false false true false + e false false false true
  | false, false, true, true =>
      e false true false false - e false false true false
  | false, true, false, false =>
      e false false true false - e false false false true
  | false, true, false, true =>
      e false false false true - e false true false false
  | false, true, true, false =>
      e false true true true + e true false true true +
        e true true false true + e true true true false
  | false, true, true, true =>
      e true false true true - e true true false true
  | true, false, false, false =>
      e true true false true - e true true true false
  | true, false, false, true =>
      e true true true false - e true false true true
  | true, false, true, false =>
      e true true false false + e false true false true
  | true, false, true, true =>
      e true true false false + e false true true false
  | true, true, false, false =>
      e true false true false + e false false true true
  | true, true, false, true =>
      e true false true false + e false true true false
  | true, true, true, false =>
      e true false false true + e false false true true
  | true, true, true, true =>
      e true false false true + e false true false true

private def starIntCast :
    Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℤ →+* Op (Fin 4) :=
  RingHom.mapMatrix (Int.castRingHom ℂ)

private theorem star_pair_cast (s t : Fin 2 → Bool) :
    starPair s t = (1 / 4 : ℂ) * (starPairInt s t : ℂ) := by
  classical
  unfold starPair starPairInt
  split_ifs <;> norm_num

private theorem star_bond_cast (j : Fin 3) :
    embed (starPairSites j) starPair =
      (1 / 4 : ℂ) • starIntCast (starBondInt j) := by
  classical
  apply Matrix.ext
  intro s t
  change embed (starPairSites j) starPair s t =
    (1 / 4 : ℂ) * (starBondInt j s t : ℂ)
  unfold starBondInt
  by_cases h : ∀ v : Fin 4,
      (∀ w : Fin 2, starPairSites j w ≠ v) → s v = t v
  · have h' : ∀ v, v ∉ Set.range (starPairSites j) → s v = t v := by
      simpa only [Set.mem_range, not_exists] using h
    rw [embed_apply_of _ _ h', if_pos h]
    exact star_pair_cast _ _
  · have h' : ¬ ∀ v, v ∉ Set.range (starPairSites j) → s v = t v := by
      simpa only [Set.mem_range, not_exists] using h
    rw [embed_apply_of_not _ _ h', if_neg h]
    simp

set_option maxRecDepth 4096 in
private theorem star_gram_cast :
    starGram =
      ((1 + Complex.I) / 2 : ℂ) • starIntCast starGramInt := by
  classical
  apply Matrix.ext
  intro s t
  change starGram s t =
    ((1 + Complex.I) / 2 : ℂ) * (starGramInt s t : ℂ)
  have he (a b c d : Bool) :
      (↑(if t = ![a, b, c, d] then (1 : ℤ) else 0) : ℂ) =
        (if t = ![a, b, c, d] then (1 : ℂ) else 0) := by
    split_ifs <;> norm_num
  cases hs0 : s 0 <;>
    cases hs1 : s 1 <;>
    cases hs2 : s 2 <;>
    cases hs3 : s 3 <;>
    simp only [starGram, starGramInt, hs0, hs1, hs2, hs3,
      Int.cast_add, Int.cast_sub, Int.cast_mul, he,
      Int.cast_ofNat, Nat.cast_ofNat]

private theorem star_gram_int_transpose :
    starIntCast (starGramIntᵀ) = (starIntCast starGramInt)ᴴ := by
  apply Matrix.ext
  intro s t
  change (starGramInt t s : ℂ) = star (starGramInt t s : ℂ)
  simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem star_integer_certificate :
    (∑ j : Fin 3, starBondInt j) +
        (5 : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℤ) =
      starGramIntᵀ * starGramInt + starGramIntᵀ * starGramInt := by
  apply Matrix.ext
  intro s t
  simp only [Matrix.add_apply, Finset.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, star_sum_config, star_sum_fin3]
  rw [star_config_eta s, star_config_eta t]
  cases hs0 : s 0 <;>
    cases hs1 : s 1 <;>
    cases hs2 : s 2 <;>
    cases hs3 : s 3 <;>
    cases ht0 : t 0 <;>
    cases ht1 : t 1 <;>
    cases ht2 : t 2 <;>
    cases ht3 : t 3 <;>
    decide

private theorem star_gram_identity :
    (∑ a : Fin 3, ∑ j : Fin 3,
        spin (![Axis.X, Axis.Y, Axis.Z] a) (0 : Fin 4) *
          spin (![Axis.X, Axis.Y, Axis.Z] a) j.succ
      + (5 / 4 : ℂ) • (1 : Op (Fin 4))) =
      starGramᴴ * starGram := by
  classical
  let R : Op (Fin 4) := starIntCast starGramInt
  let q : ℂ := (1 + Complex.I) / 2
  have hq : star q * q = (1 / 2 : ℂ) := by
    norm_num [q, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im]
  have hG : starGramᴴ * starGram =
      (1 / 2 : ℂ) • (Rᴴ * R) := by
    rw [star_gram_cast]
    change star (q • R) * (q • R) =
      (1 / 2 : ℂ) • (star R * R)
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hq]
  have hcastfive :
      starIntCast (5 : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℤ) =
        (5 : Op (Fin 4)) := by
    simpa using (map_natCast starIntCast 5)
  have hc :
      (∑ j : Fin 3, starIntCast (starBondInt j)) + (5 : Op (Fin 4)) =
        Rᴴ * R + Rᴴ * R := by
    simpa [R, star_gram_int_transpose, hcastfive] using
      congrArg starIntCast star_integer_certificate
  have hfive : (5 : Op (Fin 4)) =
      (5 : ℂ) • (1 : Op (Fin 4)) := by
    apply Matrix.ext
    intro s t
    change (if s = t then (5 : ℂ) else 0) =
      (5 : ℂ) * (if s = t then 1 else 0)
    by_cases hst : s = t <;> simp [hst]
  rw [star_sum_pairs, hG]
  simp_rw [star_bond_cast]
  rw [← Finset.smul_sum]
  calc
    _ = (1 / 4 : ℂ) •
        ((∑ j : Fin 3, starIntCast (starBondInt j)) + (5 : Op (Fin 4))) := by
      rw [hfive, smul_add, smul_smul]
      norm_num
    _ = (1 / 4 : ℂ) • (Rᴴ * R + Rᴴ * R) :=
      congrArg (fun M : Op (Fin 4) => (1 / 4 : ℂ) • M) hc
    _ = (1 / 2 : ℂ) • (Rᴴ * R) := by
      rw [smul_add, ← add_smul]
      norm_num

private theorem star_state_map_add (ω : State) (A B : LocalAlgebra) :
    ω (A + B) = ω A + ω B := by
  simp

private theorem star_state_map_smul (ω : State) (c : ℂ) (A : LocalAlgebra) :
    ω (c • A) = c * ω A := by
  simp [smul_eq_mul]

private theorem star_state_map_sum {ι : Type*} (ω : State)
    (s : Finset ι) (A : ι → LocalAlgebra) :
    ω (∑ i ∈ s, A i) = ∑ i ∈ s, ω (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp [hi, ih]

/-- The operator `S₀ · (S₁ + S₂ + S₃) + 5/4` on four spins is positive semidefinite. -/
theorem posSemidef_star :
    (∑ a : Fin 3, ∑ j : Fin 3,
        spin (![Axis.X, Axis.Y, Axis.Z] a) (0 : Fin 4) * spin (![Axis.X, Axis.Y, Axis.Z] a) j.succ
      + (5 / 4 : ℂ) • (1 : Op (Fin 4))).PosSemidef := by
  rw [star_gram_identity]
  exact Matrix.posSemidef_conjTranspose_mul_self starGram

/-- In every state with equal correlations on all bonds, `2 c_X + c_Z ≥ -5/12`. -/
theorem star_correlation_ge {ω : State} {cX cZ : ℝ}
    (h : ∀ (c : Cell) (α : Fin 3),
      ω (LocalAlgebra.spinAt .X (c, false) * LocalAlgebra.spinAt .X (c + step α, true)) = cX ∧
      ω (LocalAlgebra.spinAt .Y (c, false) * LocalAlgebra.spinAt .Y (c + step α, true)) = cX ∧
      ω (LocalAlgebra.spinAt .Z (c, false) * LocalAlgebra.spinAt .Z (c + step α, true)) = cZ) :
    -(5 / 12) ≤ 2 * cX + cZ := by
  classical
  let site : Fin 4 → Site :=
    ![((0, 0), false), (step 0, true), (step 1, true), (step 2, true)]
  have hsite : Function.Injective site := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [site, step]
  let X : Finset Site := Finset.univ.image site
  let f : Fin 4 ↪ X :=
    { toFun := fun i =>
        ⟨site i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      inj' := by
        intro i j hij
        exact hsite (congrArg Subtype.val hij) }
  let T : Op (Fin 4) →⋆ₐ[ℂ] LocalAlgebra :=
    (LocalAlgebra.ofLocal X).comp (embedHom f)
  have hT (a : Axis) (i : Fin 4) :
      T (spin a i) = LocalAlgebra.spinAt a (site i) := by
    change LocalAlgebra.ofLocal X (embed f (spin a i)) = _
    rw [embed_spin f.injective, LocalAlgebra.ofLocal_spin]
    rfl
  have hsite0 : site (0 : Fin 4) = ((0, 0), false) := rfl
  have hsite_succ (j : Fin 3) :
      site j.succ = ((0, 0) + step j, true) := by
    fin_cases j <;> simp [site, step]
  have hX (j : Fin 3) :
      ω (T (spin .X (0 : Fin 4) * spin .X j.succ)) = (cX : ℂ) := by
    simpa only [map_mul, hT, hsite0, hsite_succ] using (h (0, 0) j).1
  have hY (j : Fin 3) :
      ω (T (spin .Y (0 : Fin 4) * spin .Y j.succ)) = (cX : ℂ) := by
    simpa only [map_mul, hT, hsite0, hsite_succ] using (h (0, 0) j).2.1
  have hZ (j : Fin 3) :
      ω (T (spin .Z (0 : Fin 4) * spin .Z j.succ)) = (cZ : ℂ) := by
    simpa only [map_mul, hT, hsite0, hsite_succ] using (h (0, 0) j).2.2
  have hp : (0 : ℂ) ≤
      ω (T (∑ a : Fin 3, ∑ j : Fin 3,
        spin (![Axis.X, Axis.Y, Axis.Z] a) (0 : Fin 4) *
          spin (![Axis.X, Axis.Y, Axis.Z] a) j.succ
        + (5 / 4 : ℂ) • (1 : Op (Fin 4)))) := by
    rw [star_gram_identity]
    change (0 : ℂ) ≤ ω (T (star starGram * starGram))
    rw [map_mul, map_star]
    exact ω.nonneg (T starGram)
  simp only [map_add, map_sum, map_smul, map_one,
    star_state_map_add, star_state_map_sum, star_state_map_smul,
    ω.map_one, smul_eq_mul, mul_one] at hp
  rw [star_sum_fin3 (fun a : Fin 3 =>
    ∑ j : Fin 3,
      ω (T (spin (![Axis.X, Axis.Y, Axis.Z] a) (0 : Fin 4) *
        spin (![Axis.X, Axis.Y, Axis.Z] a) j.succ)))] at hp
  change (0 : ℂ) ≤
    (∑ j : Fin 3, ω (T (spin .X (0 : Fin 4) * spin .X j.succ))) +
      (∑ j : Fin 3, ω (T (spin .Y (0 : Fin 4) * spin .Y j.succ))) +
      (∑ j : Fin 3, ω (T (spin .Z (0 : Fin 4) * spin .Z j.succ))) +
      (5 / 4 : ℂ) at hp
  simp only [hX, hY, hZ] at hp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hp
  have hr := (RCLike.nonneg_iff.mp hp).1
  norm_num [nsmul_eq_mul, Complex.mul_re, Complex.mul_im] at hr
  linarith

end HoneycombXXZ
