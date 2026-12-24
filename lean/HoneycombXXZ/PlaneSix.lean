-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SixSite

/-!
# The six-site certificate for the component `X` at `Δ = 0`
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

/-- **The six-site operator `M_X(0)`**: the static functional of the weight
`w(y) = (13 - 218 y + 210 y² + 995 y³)/1000`, minus the linearized cap
`(48 + 215 T_X + 177 T_Z)/1000`, minus the energy constraint with the multiplier `1522/1000`, plus
differences of means over parts of a shell and the whole shell, minus `1/100`. -/
def planeSixOperator : Op (Fin 6) :=
  ((13 / 1000 : ℂ) * (1 / 4)) • 1
    + (-218 / 1000 : ℂ) • meanOperator .X shellOne
    + (210 / 1000 : ℂ) • ((1 / 3 : ℂ) • ((1 / 4 : ℂ) • 1) + (2 / 3 : ℂ) • meanOperator .X shellTwo)
    + (995 / 1000 : ℂ) • ((5 / 9 : ℂ) • meanOperator .X shellOne
        + (2 / 9 : ℂ) • meanOperator .X shellThree + (2 / 9 : ℂ) • meanOperator .X shellFour)
    - ((48 / 1000 : ℂ) • 1 + (215 / 1000 : ℂ) • meanOperator .X shellOne
        + (177 / 1000 : ℂ) • meanOperator .Z shellOne)
    - (1522 / 1000 : ℂ) • ((2 : ℂ) • meanOperator .X shellOne + (2 / 3 * (-419 / 1000) : ℂ) • 1)
    + (-352 / 1000 : ℂ) • (meanOperator .X outerOne - meanOperator .X shellOne)
    + (1636 / 1000 : ℂ) • (meanOperator .Z outerOne - meanOperator .Z shellOne)
    + (813 / 1000 : ℂ) • (meanOperator .X outerTwo - meanOperator .X shellTwo)
    + (105 / 1000 : ℂ) • (meanOperator .Z outerTwo - meanOperator .Z shellTwo)
    - (1 / 100 : ℂ) • 1

/-- The entries of the operator as rational numbers. -/
def planeSixEntry (s t : Fin 6 → Bool) : ℚ :=
  (if s = t then 13 / 4000 + 210 / 12000 - 48 / 1000 + 1522 / 1000 * (2 / 3 * (419 / 1000)) - 1 / 100
    else 0)
    + (-218 / 1000 + 995 / 1000 * (5 / 9) - 215 / 1000 - 2 * (1522 / 1000) + 352 / 1000)
        * meanEntry .X shellOne s t
    + (210 / 1000 * (2 / 3) - 813 / 1000) * meanEntry .X shellTwo s t
    + 995 / 1000 * (2 / 9) * (meanEntry .X shellThree s t + meanEntry .X shellFour s t)
    + (-177 / 1000 - 1636 / 1000) * meanEntry .Z shellOne s t
    + -352 / 1000 * meanEntry .X outerOne s t + 1636 / 1000 * meanEntry .Z outerOne s t
    + 813 / 1000 * meanEntry .X outerTwo s t
    + 105 / 1000 * (meanEntry .Z outerTwo s t - meanEntry .Z shellTwo s t)

theorem planeSixOperator_apply (s t : Fin 6 → Bool) :
    planeSixOperator s t = (planeSixEntry s t : ℂ) := by
  unfold planeSixOperator planeSixEntry
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [meanOperator_apply .X shellOne (by decide),
      meanOperator_apply .X shellTwo (by decide),
      meanOperator_apply .X shellThree (by decide),
      meanOperator_apply .X shellFour (by decide),
      meanOperator_apply .Z shellOne (by decide),
      meanOperator_apply .X outerOne (by decide),
      meanOperator_apply .Z outerOne (by decide),
      meanOperator_apply .X outerTwo (by decide),
      meanOperator_apply .Z outerTwo (by decide),
      meanOperator_apply .Z shellTwo (by decide)]
  by_cases hst : s = t
  · simp only [if_pos hst]; push_cast; ring
  · simp only [if_neg hst]; push_cast; ring

/-! ### Helper definitions and lemmas for `posSemidef_planeSixOperator` -/

private def sixSignInt (p : Fin 6 × Fin 6) : ℤ :=
  if (sixSites p.1).2 = (sixSites p.2).2 then 1 else -1

private lemma sixSign_eq_int (p : Fin 6 × Fin 6) : sixSign p = (sixSignInt p : ℚ) := by
  unfold sixSign sixSignInt
  split_ifs <;> norm_num

private def signInt (p : Fin 6 × Fin 6) (s t : Fin 6 → Bool) : ℤ :=
  if s = t then (if s p.1 = s p.2 then 1 else -1) else 0

private lemma signEntry_eq_div (p : Fin 6 × Fin 6) (s t : Fin 6 → Bool) :
    signEntry p s t = (signInt p s t : ℚ) / 4 := by
  unfold signEntry signInt
  split_ifs <;> norm_num

private def exchInt (p : Fin 6 × Fin 6) (s t : Fin 6 → Bool) : ℤ :=
  if s p.1 ≠ s p.2 ∧ t p.1 = s p.2 ∧ t p.2 = s p.1 ∧ ∀ i, i ≠ p.1 → i ≠ p.2 → s i = t i then 1
  else 0

private lemma exchangeEntry_eq_div (p : Fin 6 × Fin 6) (s t : Fin 6 → Bool) :
    exchangeEntry p s t = (exchInt p s t : ℚ) / 4 := by
  unfold exchangeEntry exchInt
  split_ifs <;> norm_num

private def sumZInt (S : List (Fin 6 × Fin 6)) (s t : Fin 6 → Bool) : ℤ :=
  (S.map fun p => sixSignInt p * signInt p s t).sum

private def sumXInt (S : List (Fin 6 × Fin 6)) (s t : Fin 6 → Bool) : ℤ :=
  (S.map fun p => sixSignInt p * exchInt p s t).sum

private lemma meanEntry_Z_eq (S : List (Fin 6 × Fin 6)) (s t : Fin 6 → Bool) :
    meanEntry .Z S s t = (sumZInt S s t : ℚ) / (4 * (S.length : ℚ)) := by
  unfold meanEntry sumZInt
  have h : (S.map fun p => sixSign p * signEntry p s t).sum =
      ((S.map fun p => sixSignInt p * signInt p s t).sum : ℚ) / 4 := by
    induction S with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, sixSign_eq_int, signEntry_eq_div, Int.cast_add, Int.cast_mul]
      ring
  rw [h]; ring

private lemma meanEntry_X_eq (S : List (Fin 6 × Fin 6)) (s t : Fin 6 → Bool) :
    meanEntry .X S s t = (sumXInt S s t : ℚ) / (4 * (S.length : ℚ)) := by
  unfold meanEntry sumXInt
  have h : (S.map fun p => sixSign p * exchangeEntry p s t).sum =
      ((S.map fun p => sixSignInt p * exchInt p s t).sum : ℚ) / 4 := by
    induction S with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, sixSign_eq_int, exchangeEntry_eq_div, Int.cast_add, Int.cast_mul]
      ring
  rw [h]; ring

private def planeSixInt (s t : Fin 6 → Bool) : ℤ :=
  (if s = t then 3491058 else 0)
    + (-1157500) * sumXInt shellOne s t
    + (-252375) * sumXInt shellTwo s t
    + 248750 * sumXInt shellThree s t
    + 248750 * sumXInt shellFour s t
    + (-815850) * sumZInt shellOne s t
    + (-198000) * sumXInt outerOne s t
    + 920250 * sumZInt outerOne s t
    + 914625 * sumXInt outerTwo s t
    + 118125 * sumZInt outerTwo s t
    + (-39375) * sumZInt shellTwo s t

private lemma planeSixEntry_eq_div (s t : Fin 6 → Bool) :
    planeSixEntry s t = (planeSixInt s t : ℚ) / 9000000 := by
  unfold planeSixEntry planeSixInt
  simp only [meanEntry_Z_eq, meanEntry_X_eq]
  have h1 : shellOne.length = 5 := rfl
  have h2 : shellTwo.length = 6 := rfl
  have h3 : shellThree.length = 2 := rfl
  have h4 : shellFour.length = 2 := rfl
  have h5 : outerOne.length = 4 := rfl
  have h6 : outerTwo.length = 2 := rfl
  rw [h1, h2, h3, h4, h5, h6]
  by_cases hst : s = t
  · simp only [if_pos hst]; push_cast; ring
  · simp only [if_neg hst]; push_cast; ring

private def planeSixIntComb (s t : Fin 6 → Bool) : ℤ :=
  (if s = t then 3491058 else 0)
    + 78750 * signInt (0, 1) s t + (-104400) * signInt (0, 2) s t
    + (-39375) * signInt (0, 3) s t + (-104400) * signInt (1, 2) s t
    + (-39375) * signInt (1, 3) s t + 815850 * signInt (2, 3) s t
    + (-39375) * signInt (2, 4) s t + (-39375) * signInt (2, 5) s t
    + (-104400) * signInt (3, 4) s t + (-104400) * signInt (3, 5) s t
    + 78750 * signInt (4, 5) s t
    + 662250 * exchInt (0, 1) s t + 1355500 * exchInt (0, 2) s t
    + (-252375) * exchInt (0, 3) s t + (-248750) * exchInt (0, 4) s t
    + (-248750) * exchInt (0, 5) s t + 1355500 * exchInt (1, 2) s t
    + (-252375) * exchInt (1, 3) s t + (-248750) * exchInt (1, 4) s t
    + (-248750) * exchInt (1, 5) s t + 1157500 * exchInt (2, 3) s t
    + (-252375) * exchInt (2, 4) s t + (-252375) * exchInt (2, 5) s t
    + 1355500 * exchInt (3, 4) s t + 1355500 * exchInt (3, 5) s t
    + 662250 * exchInt (4, 5) s t

private lemma planeSixInt_eq_comb (s t : Fin 6 → Bool) :
    planeSixInt s t = planeSixIntComb s t := by
  unfold planeSixInt planeSixIntComb sumZInt sumXInt
    shellOne shellTwo shellThree shellFour outerOne outerTwo
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hs01 : sixSignInt (0, 1) = 1 := by decide
  have hs02 : sixSignInt (0, 2) = -1 := by decide
  have hs03 : sixSignInt (0, 3) = 1 := by decide
  have hs04 : sixSignInt (0, 4) = -1 := by decide
  have hs05 : sixSignInt (0, 5) = -1 := by decide
  have hs12 : sixSignInt (1, 2) = -1 := by decide
  have hs13 : sixSignInt (1, 3) = 1 := by decide
  have hs14 : sixSignInt (1, 4) = -1 := by decide
  have hs15 : sixSignInt (1, 5) = -1 := by decide
  have hs23 : sixSignInt (2, 3) = -1 := by decide
  have hs24 : sixSignInt (2, 4) = 1 := by decide
  have hs25 : sixSignInt (2, 5) = 1 := by decide
  have hs34 : sixSignInt (3, 4) = -1 := by decide
  have hs35 : sixSignInt (3, 5) = -1 := by decide
  have hs45 : sixSignInt (4, 5) = 1 := by decide
  simp only [hs01, hs02, hs03, hs04, hs05, hs12, hs13, hs14, hs15,
    hs23, hs24, hs25, hs34, hs35, hs45]
  ring

private def bitNat (n i : Nat) : Bool := (n / 2 ^ i) % 2 == 1

private def decode (n : Fin 64) : Fin 6 → Bool :=
  fun i => bitNat n.val i.val

private def encodeNat (s : Fin 6 → Bool) : Nat :=
  (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0)
    + (if s 3 then 8 else 0) + (if s 4 then 16 else 0) + (if s 5 then 32 else 0)

private lemma encodeNat_lt (s : Fin 6 → Bool) : encodeNat s < 64 := by
  unfold encodeNat
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;> decide

private def encode (s : Fin 6 → Bool) : Fin 64 :=
  ⟨encodeNat s, encodeNat_lt s⟩

private lemma encode_decode (n : Fin 64) : encode (decode n) = n := by
  apply Fin.ext
  change encodeNat (decode n) = n.val
  revert n
  decide +kernel

private lemma decode_encode (s : Fin 6 → Bool) : decode (encode s) = s := by
  have h : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6),
      bitNat ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
        + (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) i.val =
      (match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5) := by
    decide +kernel
  funext i
  have hi := h (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) i
  change bitNat (encodeNat s) i.val = s i
  unfold encodeNat
  rw [hi]
  fin_cases i <;> rfl

private def allRange (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allRange p k && p k

private lemma allRange_iff (p : Nat → Bool) (n : Nat) :
    allRange p n = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [allRange]
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

private def existsRange (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => existsRange p k || p k

private lemma existsRange_iff (p : Nat → Bool) (n : Nat) :
    existsRange p n = true ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [existsRange]
  | succ k ih =>
    simp only [existsRange, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
      · exact ⟨k, Nat.lt_succ_self k, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hp⟩
      · exact Or.inr hp

private lemma bitNat_xor_pair_check :
    allRange (fun i => allRange (fun j =>
      if i < j then
        allRange (fun a =>
          let b := a ^^^ (2 ^ i + 2 ^ j)
          decide (b < 64) &&
          allRange (fun k =>
            bitNat b k == if k == i || k == j then !bitNat a k else bitNat a k) 6) 64
      else true) 6) 6 = true := by
  decide +kernel

private lemma bitNat_xor_pair {i j : Fin 6} (hij : i < j) (a : Fin 64) :
    (a.val ^^^ (2 ^ i.val + 2 ^ j.val)) < 64 ∧
    ∀ k : Fin 6, bitNat (a.val ^^^ (2 ^ i.val + 2 ^ j.val)) k.val =
      if k = i ∨ k = j then !bitNat a.val k.val else bitNat a.val k.val := by
  have h1 := (allRange_iff _ 6).mp bitNat_xor_pair_check i.val i.isLt
  have h2 := (allRange_iff _ 6).mp h1 j.val j.isLt
  have hij' : i.val < j.val := hij
  rw [if_pos hij'] at h2
  have h3 := (allRange_iff _ 64).mp h2 a.val a.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  refine ⟨h3.1, fun k => ?_⟩
  have h4 := (allRange_iff _ 6).mp h3.2 k.val k.isLt
  simp only [beq_iff_eq] at h4
  rw [h4]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp
    · have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      simp [hki, hkj, hki', hkj']

private lemma exchInt_decode {i j : Fin 6} (hij : i < j) (a b : Fin 64) :
    exchInt (i, j) (decode a) (decode b) =
      if (b.val == (a.val ^^^ (2 ^ i.val + 2 ^ j.val))) &&
         (bitNat a.val i.val != bitNat a.val j.val) then 1 else 0 := by
  obtain ⟨hlt, hbits⟩ := bitNat_xor_pair hij a
  unfold exchInt
  dsimp only
  have hiff :
      (decode a i ≠ decode a j ∧ decode b i = decode a j ∧ decode b j = decode a i ∧
        ∀ k, k ≠ i → k ≠ j → decode a k = decode b k) ↔
      ((b.val == (a.val ^^^ (2 ^ i.val + 2 ^ j.val))) &&
        (bitNat a.val i.val != bitNat a.val j.val)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decode]
    constructor
    · rintro ⟨hne, hbi, hbj, hrest⟩
      refine ⟨?_, hne⟩
      let b' : Fin 64 := ⟨a.val ^^^ (2 ^ i.val + 2 ^ j.val), hlt⟩
      have hdec : decode b = decode b' := by
        funext k
        change bitNat b.val k.val = bitNat (a.val ^^^ (2 ^ i.val + 2 ^ j.val)) k.val
        rw [hbits k]
        by_cases hki : k = i
        · subst hki
          simp only [true_or, ↓reduceIte, hbi]
          cases h1 : bitNat a.val k.val <;> cases h2 : bitNat a.val j.val <;> simp_all
        · by_cases hkj : k = j
          · subst hkj
            simp only [or_true, ↓reduceIte, hbj]
            cases h1 : bitNat a.val i.val <;> cases h2 : bitNat a.val k.val <;> simp_all
          · simp only [hki, hkj, or_self, ↓reduceIte]
            exact (hrest k hki hkj).symm
      have hb_eq : b = b' := by
        have := congrArg encode hdec
        rwa [encode_decode, encode_decode] at this
      exact congrArg Fin.val hb_eq
    · rintro ⟨hb, hne⟩
      refine ⟨hne, ?_, ?_, ?_⟩
      · rw [hb, hbits i, if_pos (Or.inl rfl)]
        cases h1 : bitNat a.val i.val <;> cases h2 : bitNat a.val j.val <;> simp_all
      · rw [hb, hbits j, if_pos (Or.inr rfl)]
        cases h1 : bitNat a.val i.val <;> cases h2 : bitNat a.val j.val <;> simp_all
      · intro k hki hkj
        rw [hb, hbits k, if_neg (by rintro (rfl | rfl) <;> contradiction)]
  by_cases h1 : decode a i ≠ decode a j ∧ decode b i = decode a j ∧ decode b j = decode a i ∧
      ∀ k, k ≠ i → k ≠ j → decode a k = decode b k
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (mt hiff.mpr h1)]

private def zPair (i j a : Nat) (c : ℤ) : ℤ :=
  if bitNat a i == bitNat a j then c else -c

private def xPair (i j a b : Nat) (c : ℤ) : ℤ :=
  if (b == (a ^^^ (2 ^ i + 2 ^ j))) && (bitNat a i != bitNat a j) then c else 0

private def planeSixIntFast (a b : Nat) : ℤ :=
  if a == b then
    3491058
      + zPair 0 1 a 78750
      + zPair 0 2 a (-104400)
      + zPair 0 3 a (-39375)
      + zPair 1 2 a (-104400)
      + zPair 1 3 a (-39375)
      + zPair 2 3 a 815850
      + zPair 2 4 a (-39375)
      + zPair 2 5 a (-39375)
      + zPair 3 4 a (-104400)
      + zPair 3 5 a (-104400)
      + zPair 4 5 a 78750
  else
    xPair 0 1 a b 662250
      + xPair 0 2 a b 1355500
      + xPair 0 3 a b (-252375)
      + xPair 0 4 a b (-248750)
      + xPair 0 5 a b (-248750)
      + xPair 1 2 a b 1355500
      + xPair 1 3 a b (-252375)
      + xPair 1 4 a b (-248750)
      + xPair 1 5 a b (-248750)
      + xPair 2 3 a b 1157500
      + xPair 2 4 a b (-252375)
      + xPair 2 5 a b (-252375)
      + xPair 3 4 a b 1355500
      + xPair 3 5 a b 1355500
      + xPair 4 5 a b 662250

private lemma signInt_decode_self (i j : Fin 6) (a : Fin 64) (c : ℤ) :
    c * signInt (i, j) (decode a) (decode a) = zPair i.val j.val a.val c := by
  unfold signInt zPair decode
  simp only [↓reduceIte]
  cases h1 : bitNat a.val i.val <;> cases h2 : bitNat a.val j.val <;> simp [h1, h2]

private lemma signInt_decode_ne (i j : Fin 6) {a b : Fin 64} (hab : a ≠ b) :
    signInt (i, j) (decode a) (decode b) = 0 := by
  unfold signInt
  rw [if_neg]
  intro h
  apply hab
  have := congrArg encode h
  rwa [encode_decode, encode_decode] at this

private lemma exchInt_decode_self (i j : Fin 6) (a : Fin 64) :
    exchInt (i, j) (decode a) (decode a) = 0 := by
  unfold exchInt
  rw [if_neg]
  rintro ⟨hne, h1, -, -⟩
  exact hne h1

private lemma xPair_eq_mul_exchInt {i j : Fin 6} (hij : i < j) (a b : Fin 64) (c : ℤ) :
    c * exchInt (i, j) (decode a) (decode b) = xPair i.val j.val a.val b.val c := by
  rw [exchInt_decode hij a b]
  unfold xPair
  split_ifs <;> ring

private lemma planeSixInt_decode_eq_fast (a b : Fin 64) :
    planeSixInt (decode a) (decode b) = planeSixIntFast a.val b.val := by
  rw [planeSixInt_eq_comb]
  unfold planeSixIntComb planeSixIntFast
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ↓reduceIte, signInt_decode_self, exchInt_decode_self,
      mul_zero, add_zero]
    rfl
  · have hne_val : (a.val == b.val) = false :=
      beq_eq_false_iff_ne.mpr fun h => hab (Fin.ext h)
    have hne_dec : decode a ≠ decode b := fun h => hab (by
      have := congrArg encode h; rwa [encode_decode, encode_decode] at this)
    simp only [hne_val, Bool.false_eq_true, ↓reduceIte, if_neg hne_dec,
      signInt_decode_ne _ _ hab, mul_zero, add_zero, zero_add]
    rw [xPair_eq_mul_exchInt (by decide : (0 : Fin 6) < 1),
        xPair_eq_mul_exchInt (by decide : (0 : Fin 6) < 2),
        xPair_eq_mul_exchInt (by decide : (0 : Fin 6) < 3),
        xPair_eq_mul_exchInt (by decide : (0 : Fin 6) < 4),
        xPair_eq_mul_exchInt (by decide : (0 : Fin 6) < 5),
        xPair_eq_mul_exchInt (by decide : (1 : Fin 6) < 2),
        xPair_eq_mul_exchInt (by decide : (1 : Fin 6) < 3),
        xPair_eq_mul_exchInt (by decide : (1 : Fin 6) < 4),
        xPair_eq_mul_exchInt (by decide : (1 : Fin 6) < 5),
        xPair_eq_mul_exchInt (by decide : (2 : Fin 6) < 3),
        xPair_eq_mul_exchInt (by decide : (2 : Fin 6) < 4),
        xPair_eq_mul_exchInt (by decide : (2 : Fin 6) < 5),
        xPair_eq_mul_exchInt (by decide : (3 : Fin 6) < 4),
        xPair_eq_mul_exchInt (by decide : (3 : Fin 6) < 5),
        xPair_eq_mul_exchInt (by decide : (4 : Fin 6) < 5)]
    rfl

private def popcount (n : Nat) : Nat :=
  (if bitNat n 0 then 1 else 0) + (if bitNat n 1 then 1 else 0) +
  (if bitNat n 2 then 1 else 0) + (if bitNat n 3 then 1 else 0) +
  (if bitNat n 4 then 1 else 0) + (if bitNat n 5 then 1 else 0)

private lemma popcount_lt_seven_check :
    allRange (fun a => decide (popcount a < 7)) 64 = true := by
  decide +kernel

private lemma popcount_lt_seven (a : Fin 64) : popcount a.val < 7 :=
  decide_eq_true_eq.mp ((allRange_iff _ 64).mp popcount_lt_seven_check a.val a.isLt)

private lemma planeSixIntFast_symm_check :
    allRange (fun a => allRange (fun b =>
      planeSixIntFast a b == planeSixIntFast b a) 64) 64 = true := by
  decide +kernel

private lemma planeSixIntFast_symm {a b : Nat} (ha : a < 64) (hb : b < 64) :
    planeSixIntFast a b = planeSixIntFast b a :=
  beq_iff_eq.mp ((allRange_iff _ 64).mp ((allRange_iff _ 64).mp planeSixIntFast_symm_check a ha) b hb)

private lemma planeSixIntFast_flip_check :
    allRange (fun a => allRange (fun b =>
      planeSixIntFast (63 - a) (63 - b) == planeSixIntFast a b) 64) 64 = true := by
  decide +kernel

private lemma planeSixIntFast_flip {a b : Nat} (ha : a < 64) (hb : b < 64) :
    planeSixIntFast (63 - a) (63 - b) = planeSixIntFast a b :=
  beq_iff_eq.mp ((allRange_iff _ 64).mp ((allRange_iff _ 64).mp planeSixIntFast_flip_check a ha) b hb)

private lemma planeSixIntFast_sector_check :
    allRange (fun a => allRange (fun b =>
      if popcount a == popcount b then true else planeSixIntFast a b == 0) 64) 64 = true := by
  decide +kernel

private lemma planeSixIntFast_sector {a b : Nat} (ha : a < 64) (hb : b < 64)
    (hne : popcount a ≠ popcount b) :
    planeSixIntFast a b = 0 := by
  have h := (allRange_iff _ 64).mp ((allRange_iff _ 64).mp planeSixIntFast_sector_check a ha) b hb
  have hbeq : (popcount a == popcount b) = false := beq_eq_false_iff_ne.mpr hne
  rw [if_neg (by simp [hbeq])] at h
  exact beq_iff_eq.mp h

private lemma planeSixEntry_symm (s t : Fin 6 → Bool) :
    planeSixEntry s t = planeSixEntry t s := by
  rw [← decode_encode s, ← decode_encode t, planeSixEntry_eq_div, planeSixEntry_eq_div,
      planeSixInt_decode_eq_fast, planeSixInt_decode_eq_fast,
      planeSixIntFast_symm (encode s).isLt (encode t).isLt]

/-! ### Integer Cholesky + diagonal dominance certificate -/

private def getRow : List (List ℤ) → Nat → List ℤ
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => getRow rs k

private def getInt : List ℤ → Nat → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getInt xs k

private def getNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNat xs k

private lemma getNat_map (f : Nat → Nat) (L : List Nat) (i : Nat) (hi : i < L.length) :
    getNat (L.map f) i = f (getNat L i) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

private def dotList : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

private def absInt (z : ℤ) : ℤ := if z < 0 then -z else z

private lemma absInt_cast_real (z : ℤ) : (absInt z : ℝ) = |(z : ℝ)| := by
  unfold absInt
  split_ifs with h
  · have h' : (z : ℝ) < 0 := by exact_mod_cast h
    rw [Int.cast_neg, abs_of_neg h']
  · have h' : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (not_lt.mp h)
    rw [abs_of_nonneg h']

private def sumRange (f : Nat → ℤ) : Nat → ℤ
  | 0 => 0
  | k + 1 => sumRange f k + f k

private lemma sumRange_eq (f : Nat → ℤ) (n : Nat) :
    sumRange f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange, Finset.sum_range_succ, ih]

private lemma dotList_eq_sumRange (n : Nat) (xs ys : List ℤ)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    dotList xs ys = ∑ k ∈ Finset.range n, getInt xs k * getInt ys k := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [dotList]
      | cons _ _ => simp at hy
    | cons _ _ => simp at hx
  | succ m ih =>
    rw [Finset.sum_range_succ']
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [dotList, getInt]
      | cons _ _ => simp [dotList, getInt]
    | cons x xs' =>
      cases ys with
      | nil => simp [dotList, getInt]
      | cons y ys' =>
        simp only [dotList, getInt]
        rw [ih xs' ys' (Nat.le_of_succ_le_succ hx) (Nat.le_of_succ_le_succ hy)]
        ring

private def checkRowLens (n : Nat) (L : List (List ℤ)) : Bool :=
  allRange (fun i => decide ((getRow L i).length ≤ n)) n

private def checkSector (n : Nat) (A : Nat → Nat → ℤ) (L : List (List ℤ)) : Bool :=
  allRange (fun i =>
    let ri := getRow L i
    decide (sumRange (fun j => absInt (A i j - dotList ri (getRow L j))) n ≤
      2 * (A i i - dotList ri ri))) n

private lemma quadForm_range_nonneg (n : Nat) (A : Nat → Nat → ℤ) (L : List (List ℤ))
    (hSymm : ∀ i < n, ∀ j < n, A i j = A j i)
    (hLen : checkRowLens n L = true)
    (hCheck : checkSector n A L = true)
    (x : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * (A i j : ℝ) * x j := by
  let R : Nat → Nat → ℝ := fun i k => (getInt (getRow L i) k : ℝ)
  let E : Nat → Nat → ℝ := fun i j => (A i j : ℝ) - ∑ k ∈ Finset.range n, R i k * R j k
  let E' : Nat → Nat → ℝ := fun i j => if i = j then 0 else E i j
  have hLen' : ∀ i < n, (getRow L i).length ≤ n := fun i hi =>
    decide_eq_true_eq.mp ((allRange_iff _ n).mp hLen i hi)
  have hDot : ∀ i < n, ∀ j < n,
      (dotList (getRow L i) (getRow L j) : ℝ) = ∑ k ∈ Finset.range n, R i k * R j k := by
    intro i hi j hj
    rw [dotList_eq_sumRange n (getRow L i) (getRow L j) (hLen' i hi) (hLen' j hj), Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => Int.cast_mul _ _
  have hESymm : ∀ i < n, ∀ j < n, E i j = E j i := by
    intro i hi j hj
    simp only [E, hSymm i hi j hj]
    congr 1
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hE'Symm : ∀ i < n, ∀ j < n, E' i j = E' j i := by
    intro i hi j hj
    simp only [E']
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hESymm i hi j hj]
  have hDom : ∀ i < n, ∑ j ∈ Finset.range n, |E i j| ≤ 2 * E i i := by
    intro i hi
    have h1 := decide_eq_true_eq.mp ((allRange_iff _ n).mp hCheck i hi)
    rw [sumRange_eq] at h1
    have h1R : ((∑ j ∈ Finset.range n,
        absInt (A i j - dotList (getRow L i) (getRow L j)) : ℤ) : ℝ) ≤
        ((2 * (A i i - dotList (getRow L i) (getRow L i)) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have hL : ((∑ j ∈ Finset.range n,
        absInt (A i j - dotList (getRow L i) (getRow L j)) : ℤ) : ℝ) =
        ∑ j ∈ Finset.range n, |E i j| := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [absInt_cast_real, Int.cast_sub, hDot i hi j (Finset.mem_range.mp hj)]
    have hR : ((2 * (A i i - dotList (getRow L i) (getRow L i)) : ℤ) : ℝ) = 2 * E i i := by
      push_cast
      rw [hDot i hi i hi]
    linarith
  have hDom' : ∀ i < n, ∑ j ∈ Finset.range n, |E' i j| ≤ E i i := by
    intro i hi
    have hdi := hDom i hi
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, |E i j| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hEii_nn : 0 ≤ E i i := by linarith
    have hsplit : ∑ j ∈ Finset.range n, |E i j| =
        (∑ j ∈ Finset.range n, |E' i j|) + |E i i| := by
      have h1 : ∀ j ∈ Finset.range n,
          |E i j| = |E' i j| + (if j = i then |E i i| else 0) := by
        intro j _
        by_cases hji : j = i
        · subst hji; simp [E']
        · simp [E', hji, Ne.symm hji]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      simp [Finset.mem_range.mpr hi]
    rw [abs_of_nonneg hEii_nn] at hsplit
    linarith
  have hSplit :
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * (A i j : ℝ) * x j) =
      (∑ k ∈ Finset.range n, (∑ i ∈ Finset.range n, R i k * x i) ^ 2) +
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * E i j * x j) := by
    have hT1 :
        (∑ k ∈ Finset.range n, (∑ i ∈ Finset.range n, R i k * x i) ^ 2) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          x i * (∑ k ∈ Finset.range n, R i k * R j k) * x j := by
      calc
        ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range n, R i k * x i) ^ 2
          = ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              (R i k * x i) * (R j k * x j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
              (R i k * x i) * (R j k * x j) := Finset.sum_comm
        _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
              (R i k * x i) * (R j k * x j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              x i * (∑ k ∈ Finset.range n, R i k * R j k) * x j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
    rw [hT1]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [E]
    ring
  have hT1_nn : 0 ≤ ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range n, R i k * x i) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hT2_nn : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * E i j * x j := by
    have hpair : ∀ i j, 0 ≤ |E' i j| * (x i ^ 2 + x j ^ 2) / 2 + x i * E' i j * x j := by
      intro i j
      have h1 : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      have h2 : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
      have h3 : |x j| ^ 2 = x j ^ 2 := sq_abs (x j)
      have h4 : -(x i * E' i j * x j) ≤ |x i * E' i j * x j| := neg_le_abs _
      have h5 : |x i * E' i j * x j| = |E' i j| * (|x i| * |x j|) := by
        rw [abs_mul, abs_mul]; ring
      have h6 : 0 ≤ |E' i j| := abs_nonneg _
      have h7 : |E' i j| * (|x i| * |x j|) ≤ |E' i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) h6
      linarith
    have hsum_pair :
        0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (|E' i j| * (x i ^ 2 + x j ^ 2) / 2 + x i * E' i j * x j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpair i j
    have hAbsSum :
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |E' i j| * (x i ^ 2 + x j ^ 2) / 2) =
        ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, |E' i j|) * x i ^ 2 := by
      have h1 :
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |E' i j| * (x i ^ 2 + x j ^ 2) / 2) =
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |E' i j| * x i ^ 2 / 2) +
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |E' i j| * x j ^ 2 / 2) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 :
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |E' i j| * x j ^ 2 / 2) =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |E' i j| * x i ^ 2 / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [hE'Symm j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi)]
      rw [h1, h2]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hEsplit :
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * E i j * x j) =
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * E' i j * x j) +
        ∑ i ∈ Finset.range n, E i i * x i ^ 2 := by
      have h1 : ∀ i ∈ Finset.range n,
          (∑ j ∈ Finset.range n, x i * E i j * x j) =
          (∑ j ∈ Finset.range n, x i * E' i j * x j) + E i i * x i ^ 2 := by
        intro i hi
        have h2 : ∀ j ∈ Finset.range n,
            x i * E i j * x j = x i * E' i j * x j + (if j = i then E i i * x i ^ 2 else 0) := by
          intro j _
          by_cases hji : j = i
          · subst hji; simp [E']; ring
          · simp [E', hji, Ne.symm hji]
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
        simp [hi]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have hDiagLe :
        (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, |E' i j|) * x i ^ 2) ≤
        ∑ i ∈ Finset.range n, E i i * x i ^ 2 :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hDom' i (Finset.mem_range.mp hi)) (sq_nonneg _)
    simp_rw [Finset.sum_add_distrib] at hsum_pair
    rw [hAbsSum] at hsum_pair
    linarith
  linarith

/-! ### Sector lists and integer Cholesky factors -/

private def sec0 : List Nat := [0]
private def sec1 : List Nat := [1, 2, 4, 8, 16, 32]
private def sec2 : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
private def sec3 : List Nat :=
  [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56]

private def secList : Nat → List Nat
  | 0 => sec0
  | 1 => sec1
  | 2 => sec2
  | 3 => sec3
  | 4 => sec2.map (63 - ·)
  | 5 => sec1.map (63 - ·)
  | _ => sec0.map (63 - ·)

private lemma secList_valid_check :
    allRange (fun k =>
      let L := secList k
      let n := L.length
      allRange (fun i =>
        decide (getNat L i < 64) &&
        decide (popcount (getNat L i) = k) &&
        allRange (fun j => !(getNat L i == getNat L j) || (i == j)) n) n &&
      allRange (fun a =>
        if popcount a == k then
          existsRange (fun i => getNat L i == a) n
        else true) 64) 7 = true := by
  decide +kernel

private def cholL0 : List (List ℤ) := [
  [1395]
]

private def cholL1 : List (List ℤ) := [
  [1934],
  [342, 1904],
  [701, 586, 1311],
  [-130, -109, 1001, 1234],
  [-129, -108, -76, 1137, 1554],
  [-129, -108, -76, 1137, -427, 1494]
]

private def cholL2 : List (List ℤ) := [
  [2109],
  [643, 1455],
  [643, 171, 1444],
  [-120, 849, -47, 1433],
  [-120, 53, 848, 449, 1360],
  [0, -174, -154, 1044, 755, 1819],
  [-118, -121, 67, 1010, -381, -428, 1659],
  [-118, 52, -128, -45, 1079, -428, 565, 1560],
  [0, -171, -152, 96, 70, 632, 931, 653, 1015],
  [0, 0, 0, -174, -126, 13, -72, -50, 1256, 948],
  [-118, -121, 67, 1010, -381, -428, -434, 333, 370, -365, 1477],
  [-118, 52, -128, -45, 1079, -428, 165, -522, 370, -365, 618, 1342],
  [0, -171, -152, 96, 70, 632, 114, 80, 38, -19, 1047, 670, 870],
  [0, 0, 0, -174, -126, 13, 80, 56, -93, 782, 147, 94, 1107, 773],
  [0, 0, 0, 0, 0, 0, -150, -105, -43, 1471, 185, 119, -540, 1007, 945]
]

private def cholL3 : List (List ℤ) := [
  [1599],
  [724, 1598],
  [-158, 920, 1925],
  [-158, 920, -109, 1922],
  [-158, 920, -453, -479, 1809],
  [-156, 70, 658, -9, 862, 1139],
  [-156, 70, -46, 656, 862, -64, 1137],
  [0, -156, -57, 71, -56, 1101, 70, 1117],
  [0, -156, 74, -53, -56, 8, 1104, 498, 1000],
  [0, 0, -129, -137, -68, -96, -102, 1314, 814, 1460],
  [-158, 920, -453, -479, -355, 448, 474, -353, -219, 401, 1545],
  [-156, 70, 658, -9, 113, 91, -74, -36, 66, 59, 1017, 985],
  [-156, 70, -46, 656, 113, -79, 87, 43, -61, 59, 1017, -367, 914],
  [0, -156, -57, 71, 84, -21, -99, 594, -198, -427, 209, 1054, 132, 839],
  [0, -156, 74, -53, 84, -97, -26, 87, 621, -427, 209, -270, 1028, 750, 377],
  [0, 0, -129, -137, -68, 125, 133, -133, -82, 609, -373, 184, 273, 1847, 438, 509],
  [0, 0, 0, 0, -137, -118, 98, 1316, -769, -763, 201, -286, -406, 508, -114, -158, 1023],
  [0, 0, 0, 0, -137, 104, -112, -102, 1521, -763, 201, -270, -416, 403, 330, -158, 891, 502],
  [0, 0, 0, 0, 0, -218, -231, 230, 142, 612, 48, -337, -498, 640, 152, 100, 1003, 263, 803],
  [0, 0, 0, 0, 0, 0, 0, -223, -138, 104, -97, 96, 141, -236, -56, 23, 231, 61, 1471, 396]
]

private lemma secList_lt64 (k : Nat) (hk : k < 7) (i : Nat) (hi : i < (secList k).length) :
    getNat (secList k) i < 64 := by
  have hsec := (allRange_iff _ 7).mp secList_valid_check k hk
  simp only [Bool.and_eq_true] at hsec
  have hi' := (allRange_iff _ (secList k).length).mp hsec.1 i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
  exact hi'.1.1

private lemma sector_base_nonneg (m : Nat) (hm : m < 4) (L : List (List ℤ))
    (hLen : checkRowLens (secList m).length L = true)
    (hCheck : checkSector (secList m).length
      (fun i j => planeSixIntFast (getNat (secList m) i) (getNat (secList m) j)) L = true)
    (x : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (secList m).length, ∑ j ∈ Finset.range (secList m).length,
      x i * (planeSixIntFast (getNat (secList m) i) (getNat (secList m) j) : ℝ) * x j :=
  quadForm_range_nonneg (secList m).length
    (fun i j => planeSixIntFast (getNat (secList m) i) (getNat (secList m) j)) L
    (fun i hi j hj =>
      planeSixIntFast_symm (secList_lt64 m (by omega) i hi) (secList_lt64 m (by omega) j hj))
    hLen hCheck x

private lemma sector0_nonneg (x : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (secList 0).length, ∑ j ∈ Finset.range (secList 0).length,
      x i * (planeSixIntFast (getNat (secList 0) i) (getNat (secList 0) j) : ℝ) * x j :=
  sector_base_nonneg 0 (by decide) cholL0 (by decide +kernel) (by decide +kernel) x

private lemma sector1_nonneg (x : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (secList 1).length, ∑ j ∈ Finset.range (secList 1).length,
      x i * (planeSixIntFast (getNat (secList 1) i) (getNat (secList 1) j) : ℝ) * x j :=
  sector_base_nonneg 1 (by decide) cholL1 (by decide +kernel) (by decide +kernel) x

private lemma sector2_nonneg (x : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (secList 2).length, ∑ j ∈ Finset.range (secList 2).length,
      x i * (planeSixIntFast (getNat (secList 2) i) (getNat (secList 2) j) : ℝ) * x j :=
  sector_base_nonneg 2 (by decide) cholL2 (by decide +kernel) (by decide +kernel) x

private lemma sector3_nonneg (x : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (secList 3).length, ∑ j ∈ Finset.range (secList 3).length,
      x i * (planeSixIntFast (getNat (secList 3) i) (getNat (secList 3) j) : ℝ) * x j :=
  sector_base_nonneg 3 (by decide) cholL3 (by decide +kernel) (by decide +kernel) x

private lemma sector_flip_nonneg (k m : Nat) (hm : m < 4)
    (hsec : secList k = (secList m).map (63 - ·))
    (hbase : ∀ x : Nat → ℝ,
      0 ≤ ∑ i ∈ Finset.range (secList m).length, ∑ j ∈ Finset.range (secList m).length,
        x i * (planeSixIntFast (getNat (secList m) i) (getNat (secList m) j) : ℝ) * x j)
    (x : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (secList k).length, ∑ j ∈ Finset.range (secList k).length,
      x i * (planeSixIntFast (getNat (secList k) i) (getNat (secList k) j) : ℝ) * x j := by
  have hEq :
      (∑ i ∈ Finset.range (secList k).length, ∑ j ∈ Finset.range (secList k).length,
        x i * (planeSixIntFast (getNat (secList k) i) (getNat (secList k) j) : ℝ) * x j) =
      ∑ i ∈ Finset.range (secList m).length, ∑ j ∈ Finset.range (secList m).length,
        x i * (planeSixIntFast (getNat (secList m) i) (getNat (secList m) j) : ℝ) * x j := by
    rw [hsec, List.length_map]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' : i < (secList m).length := Finset.mem_range.mp hi
    have hj' : j < (secList m).length := Finset.mem_range.mp hj
    rw [getNat_map (63 - ·) (secList m) i hi', getNat_map (63 - ·) (secList m) j hj',
        planeSixIntFast_flip (secList_lt64 m (by omega) i hi') (secList_lt64 m (by omega) j hj')]
  rw [hEq]
  exact hbase x

private lemma sector_quad_range_nonneg (k : Nat) (hk : k < 7) (x : Nat → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (secList k).length, ∑ j ∈ Finset.range (secList k).length,
      x i * (planeSixIntFast (getNat (secList k) i) (getNat (secList k) j) : ℝ) * x j := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sector0_nonneg x
  · exact sector1_nonneg x
  · exact sector2_nonneg x
  · exact sector3_nonneg x
  · exact sector_flip_nonneg 4 2 (by decide) rfl sector2_nonneg x
  · exact sector_flip_nonneg 5 1 (by decide) rfl sector1_nonneg x
  · exact sector_flip_nonneg 6 0 (by decide) rfl sector0_nonneg x

private lemma sum_sector_eq (k : Nat) (hk : k < 7) (f : Nat → ℝ) :
    (∑ a : Fin 64, if popcount a.val = k then f a.val else 0) =
    ∑ i ∈ Finset.range (secList k).length, f (getNat (secList k) i) := by
  have hsec := (allRange_iff _ 7).mp secList_valid_check k hk
  simp only [Bool.and_eq_true] at hsec
  have h1 : ∀ i < (secList k).length,
      getNat (secList k) i < 64 ∧ popcount (getNat (secList k) i) = k ∧
      ∀ j < (secList k).length, getNat (secList k) i = getNat (secList k) j → i = j := by
    intro i hi
    have hi' := (allRange_iff _ (secList k).length).mp hsec.1 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
    refine ⟨hi'.1.1, hi'.1.2, fun j hj hij => ?_⟩
    have hj' := (allRange_iff _ (secList k).length).mp hi'.2 j hj
    by_cases heq : i = j
    · exact heq
    · simp [hij, heq] at hj'
  have h2 : ∀ a : Fin 64, popcount a.val = k →
      ∃ i < (secList k).length, getNat (secList k) i = a.val := by
    intro a ha
    have ha' := (allRange_iff _ 64).mp hsec.2 a.val a.isLt
    have hbeq : (popcount a.val == k) = true := beq_iff_eq.mpr ha
    rw [if_pos hbeq] at ha'
    obtain ⟨i, hi, heq⟩ := (existsRange_iff _ (secList k).length).mp ha'
    exact ⟨i, hi, beq_iff_eq.mp heq⟩
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun i hi => ⟨getNat (secList k) i, (h1 i (Finset.mem_range.mp hi)).1⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h1 i (Finset.mem_range.mp hi)).2.1⟩)
    (fun i1 hi1 i2 hi2 heq =>
      (h1 i1 (Finset.mem_range.mp hi1)).2.2 i2 (Finset.mem_range.mp hi2) (congrArg Fin.val heq))
    (fun a ha => ?_)
    (fun _ _ => rfl)
  obtain ⟨i, hi, heq⟩ := h2 a (Finset.mem_filter.mp ha).2
  exact ⟨i, Finset.mem_range.mpr hi, Fin.ext heq⟩

private lemma planeSixIntFast_quad_nonneg (y : Fin 64 → ℝ) :
    0 ≤ ∑ a : Fin 64, ∑ b : Fin 64, y a * (planeSixIntFast a.val b.val : ℝ) * y b := by
  let y' : Nat → ℝ := fun n => if h : n < 64 then y ⟨n, h⟩ else 0
  have hy' : ∀ a : Fin 64, y' a.val = y a := fun a => dif_pos a.isLt
  have hdecomp :
      (∑ a : Fin 64, ∑ b : Fin 64, y a * (planeSixIntFast a.val b.val : ℝ) * y b) =
      ∑ k ∈ Finset.range 7,
        ∑ a : Fin 64, ∑ b : Fin 64,
          (if popcount a.val = k then y' a.val else 0) * (planeSixIntFast a.val b.val : ℝ) *
            (if popcount b.val = k then y' b.val else 0) := by
    have hterm : ∀ a b : Fin 64,
        y a * (planeSixIntFast a.val b.val : ℝ) * y b =
        ∑ k ∈ Finset.range 7,
          (if popcount a.val = k then y' a.val else 0) * (planeSixIntFast a.val b.val : ℝ) *
            (if popcount b.val = k then y' b.val else 0) := by
      intro a b
      by_cases hab : popcount a.val = popcount b.val
      · rw [Finset.sum_eq_single (popcount a.val)]
        · simp [hab, hy']
        · intro k _ hk
          simp [Ne.symm hk]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (popcount_lt_seven a)) hmem
      · have hz : planeSixIntFast a.val b.val = 0 :=
          planeSixIntFast_sector a.isLt b.isLt hab
        simp [hz]
    calc
      ∑ a : Fin 64, ∑ b : Fin 64, y a * (planeSixIntFast a.val b.val : ℝ) * y b
        = ∑ a : Fin 64, ∑ b : Fin 64, ∑ k ∈ Finset.range 7,
            (if popcount a.val = k then y' a.val else 0) * (planeSixIntFast a.val b.val : ℝ) *
              (if popcount b.val = k then y' b.val else 0) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
      _ = ∑ a : Fin 64, ∑ k ∈ Finset.range 7, ∑ b : Fin 64,
            (if popcount a.val = k then y' a.val else 0) * (planeSixIntFast a.val b.val : ℝ) *
              (if popcount b.val = k then y' b.val else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range 7, ∑ a : Fin 64, ∑ b : Fin 64,
            (if popcount a.val = k then y' a.val else 0) * (planeSixIntFast a.val b.val : ℝ) *
              (if popcount b.val = k then y' b.val else 0) := Finset.sum_comm
  rw [hdecomp]
  refine Finset.sum_nonneg fun k hk => ?_
  have hk7 : k < 7 := Finset.mem_range.mp hk
  have hsec_sum :
      (∑ a : Fin 64, ∑ b : Fin 64,
        (if popcount a.val = k then y' a.val else 0) * (planeSixIntFast a.val b.val : ℝ) *
          (if popcount b.val = k then y' b.val else 0)) =
      ∑ i ∈ Finset.range (secList k).length, ∑ j ∈ Finset.range (secList k).length,
        y' (getNat (secList k) i) *
          (planeSixIntFast (getNat (secList k) i) (getNat (secList k) j) : ℝ) *
          y' (getNat (secList k) j) := by
    have h1 :
        (∑ a : Fin 64, ∑ b : Fin 64,
          (if popcount a.val = k then y' a.val else 0) * (planeSixIntFast a.val b.val : ℝ) *
            (if popcount b.val = k then y' b.val else 0)) =
        ∑ a : Fin 64, if popcount a.val = k then
          ∑ b : Fin 64, if popcount b.val = k then
            y' a.val * (planeSixIntFast a.val b.val : ℝ) * y' b.val
          else 0
        else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : popcount a.val = k
      · simp only [if_pos ha]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : popcount b.val = k <;> simp [hb]
      · simp [ha]
    rw [h1, sum_sector_eq k hk7 (fun a =>
      ∑ b : Fin 64, if popcount b.val = k then
        y' a * (planeSixIntFast a b.val : ℝ) * y' b.val
      else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sum_sector_eq k hk7 (fun b =>
      y' (getNat (secList k) i) * (planeSixIntFast (getNat (secList k) i) b : ℝ) * y' b)
  rw [hsec_sum]
  exact sector_quad_range_nonneg k hk7 (fun i => y' (getNat (secList k) i))

private lemma planeSixEntry_quad_nonneg (x : (Fin 6 → Bool) → ℝ) :
    0 ≤ ∑ s : Fin 6 → Bool, ∑ t : Fin 6 → Bool, x s * (planeSixEntry s t : ℝ) * x t := by
  let e : Fin 64 ≃ (Fin 6 → Bool) := ⟨decode, encode, encode_decode, decode_encode⟩
  have h1 :
      (∑ s : Fin 6 → Bool, ∑ t : Fin 6 → Bool, x s * (planeSixEntry s t : ℝ) * x t) =
      (∑ a : Fin 64, ∑ b : Fin 64,
        x (decode a) * (planeSixIntFast a.val b.val : ℝ) * x (decode b)) / 9000000 := by
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    change x (decode a) * (planeSixEntry (decode a) (decode b) : ℝ) * x (decode b) = _
    rw [planeSixEntry_eq_div, planeSixInt_decode_eq_fast]
    push_cast
    ring
  rw [h1]
  exact div_nonneg (planeSixIntFast_quad_nonneg (fun a => x (decode a))) (by norm_num)

private lemma re_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma im_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma star_mul_ofReal_mul_re (z w : ℂ) (a : ℝ) :
    (star z * ((a : ℂ) * w)).re = z.re * a * w.re + z.im * a * w.im := by
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma star_mul_ofReal_mul_im (z w : ℂ) (a : ℝ) :
    (star z * ((a : ℂ) * w)).im = z.re * a * w.im - z.im * a * w.re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma finsupp_sum_eq_univ {α : Type*} [Fintype α]
    (f : α →₀ ℂ) (g : α → ℂ → ℂ) (hg : ∀ a, g a 0 = 0) :
    f.sum g = ∑ a : α, g a (f a) := by
  rw [Finsupp.sum]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  have hfa : f a = 0 := by
    by_contra hne
    exact ha (Finsupp.mem_support_iff.mpr hne)
  rw [hfa, hg a]

/-- The six-site operator is positive semidefinite. -/
theorem posSemidef_planeSixOperator : planeSixOperator.PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext s t
    simp only [Matrix.conjTranspose_apply, planeSixOperator_apply]
    rw [show star (planeSixEntry t s : ℂ) = (starRingEnd ℂ) (planeSixEntry t s : ℂ) from rfl,
      map_ratCast, planeSixEntry_symm t s]
  · intro x
    let u : (Fin 6 → Bool) → ℝ := fun s => (x s).re
    let v : (Fin 6 → Bool) → ℝ := fun s => (x s).im
    have hq : ∀ q : ℚ, (q : ℂ) = ((q : ℝ) : ℂ) := fun q => by push_cast; rfl
    have hsum_eq :
        (x.sum fun i xi => x.sum fun j xj => star xi * planeSixOperator i j * xj) =
        star (x : (Fin 6 → Bool) → ℂ) ⬝ᵥ planeSixOperator *ᵥ (x : (Fin 6 → Bool) → ℂ) := by
      calc
        (x.sum fun i xi => x.sum fun j xj => star xi * planeSixOperator i j * xj)
          = x.sum fun i xi => ∑ j : Fin 6 → Bool, star xi * planeSixOperator i j * x j := by
              congr 1; funext i xi
              exact finsupp_sum_eq_univ x (fun j xj => star xi * planeSixOperator i j * xj)
                (fun _ => mul_zero _)
        _ = ∑ i : Fin 6 → Bool, ∑ j : Fin 6 → Bool, star (x i) * planeSixOperator i j * x j :=
              finsupp_sum_eq_univ x
                (fun i xi => ∑ j : Fin 6 → Bool, star xi * planeSixOperator i j * x j)
                (fun i => by simp)
        _ = star (x : (Fin 6 → Bool) → ℂ) ⬝ᵥ planeSixOperator *ᵥ (x : (Fin 6 → Bool) → ℂ) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              exact mul_assoc _ _ _
    have hquad : star (x : (Fin 6 → Bool) → ℂ) ⬝ᵥ planeSixOperator *ᵥ (x : (Fin 6 → Bool) → ℂ) =
        (((∑ s, ∑ t, u s * (planeSixEntry s t : ℝ) * u t)
          + (∑ s, ∑ t, v s * (planeSixEntry s t : ℝ) * v t) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, planeSixOperator_apply,
        Finset.mul_sum, hq]
      apply Complex.ext
      · simp only [re_sum_eq, star_mul_ofReal_mul_re, Finset.sum_add_distrib, Complex.ofReal_re]
        rfl
      · simp only [im_sum_eq, star_mul_ofReal_mul_im, Finset.sum_sub_distrib, Complex.ofReal_im]
        apply sub_eq_zero.mpr
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [planeSixEntry_symm t s]
        ring
    have hval : (x.sum fun i xi => x.sum fun j xj => star xi * planeSixOperator i j * xj) =
        (((∑ s, ∑ t, u s * (planeSixEntry s t : ℝ) * u t)
          + (∑ s, ∑ t, v s * (planeSixEntry s t : ℝ) * v t) : ℝ) : ℂ) :=
      hsum_eq.trans hquad
    have hnn : 0 ≤ (∑ s, ∑ t, u s * (planeSixEntry s t : ℝ) * u t) +
        (∑ s, ∑ t, v s * (planeSixEntry s t : ℝ) * v t) :=
      add_nonneg (planeSixEntry_quad_nonneg u) (planeSixEntry_quad_nonneg v)
    have hres : (0 : ℂ) ≤
        (((∑ s, ∑ t, u s * (planeSixEntry s t : ℝ) * u t)
          + (∑ s, ∑ t, v s * (planeSixEntry s t : ℝ) * v t) : ℝ) : ℂ) := by
      first
      | exact_mod_cast hnn
      | exact ⟨by simpa using hnn, by simp⟩
    exact hval.symm ▸ hres

end HoneycombXXZ
