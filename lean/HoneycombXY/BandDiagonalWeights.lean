-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Proof of Proposition 4.3 (Characterization of Band-Diagonal 2D Honeycomb Weights)

Proves `W * laurentA = laurentA * W ↔ ∃ φ₀ φ₁, laurentStar φ₀ = φ₀ ∧ laurentStar φ₁ = φ₁ ∧ W = φ₀ • 1 + φ₁ • laurentA`
in `ℝ[z₁^{±1}, z₂^{±1}]` via prime nondivisibility in `ℝ[X][Y]`, together with
real cosine evaluation for inversion-even Laurent polynomials.
-/

namespace HoneycombXY

open scoped Matrix BigOperators
open Polynomial

section BandDiagonal

private abbrev Poly2 := Polynomial (Polynomial ℝ)

private noncomputable def poly2ToLaurent : Poly2 →+* Laurent2D :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (AddMonoidAlgebra.singleZeroRingHom : ℝ →+* Laurent2D)
      (AddMonoidAlgebra.single (1, 0) (1 : ℝ)))
    (AddMonoidAlgebra.single (0, 1) (1 : ℝ))

private lemma single_zero_one :
    AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : ℝ) = (1 : Laurent2D) := by
  change AddMonoidAlgebra.single (0 : ℤ × ℤ) (1 : ℝ) = 1
  exact (AddMonoidAlgebra.one_def).symm

private lemma single_add_mul (a b : ℤ × ℤ) (r s : ℝ) :
    AddMonoidAlgebra.single a r * AddMonoidAlgebra.single b s
      = AddMonoidAlgebra.single (a + b) (r * s) :=
  AddMonoidAlgebra.single_mul_single a b r s

private lemma single_pow_x (n : ℕ) :
    (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℝ)) ^ n
      = AddMonoidAlgebra.single ((n : ℤ), (0 : ℤ)) 1 := by
  induction n with
  | zero =>
    simpa using single_zero_one.symm
  | succ m ih =>
    rw [pow_succ, ih, single_add_mul, mul_one]
    congr 1

private lemma single_pow_y (n : ℕ) :
    (AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : ℝ)) ^ n
      = AddMonoidAlgebra.single ((0 : ℤ), (n : ℤ)) 1 := by
  induction n with
  | zero =>
    simpa using single_zero_one.symm
  | succ m ih =>
    rw [pow_succ, ih, single_add_mul, mul_one]
    congr 1

private lemma coeff_poly2ToLaurent (p : Poly2) (i j : ℕ) :
    (poly2ToLaurent p).coeff ((i : ℤ), (j : ℤ)) = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]
  | monomial m q =>
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 =>
      rw [map_add (Polynomial.monomial m), map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2]
    | monomial n c =>
      have heval : poly2ToLaurent (Polynomial.monomial m (Polynomial.monomial n c))
          = AddMonoidAlgebra.single ((n : ℤ), (m : ℤ)) c := by
        unfold poly2ToLaurent
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
        simp only [AddMonoidAlgebra.singleZeroRingHom_apply, single_pow_x, single_pow_y]
        ext; simp
      rw [heval, AddMonoidAlgebra.coeff_single, Polynomial.coeff_monomial]
      by_cases hm : m = j
      · subst hm
        simp only [↓reduceIte, Polynomial.coeff_monomial]
        by_cases hn : n = i
        · subst hn; simp
        · have hne : ((n : ℤ), (m : ℤ)) ≠ ((i : ℤ), (m : ℤ)) := by
            intro h; apply hn; exact Int.ofNat.inj (congrArg Prod.fst h)
          simp [hn, hne]
      · have hne : ((n : ℤ), (m : ℤ)) ≠ ((i : ℤ), (j : ℤ)) := by
          intro h; apply hm; exact Int.ofNat.inj (congrArg Prod.snd h)
        simp [hm, hne]

private lemma poly2ToLaurent_injective : Function.Injective poly2ToLaurent := by
  intro p q hpq
  ext j i
  have h := congrArg (fun x : Laurent2D => x.coeff ((i : ℤ), (j : ℤ))) hpq
  rwa [coeff_poly2ToLaurent, coeff_poly2ToLaurent] at h

private lemma laurentStar_single (R : ℤ × ℤ) (c : ℝ) :
    laurentStar (AddMonoidAlgebra.single R c) = AddMonoidAlgebra.single (-R) c := by
  unfold laurentStar
  simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

private lemma laurentStar_invol (x : Laurent2D) : laurentStar (laurentStar x) = x := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x, Finsupp.sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single x, Finsupp.sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [laurentStar_single, laurentStar_single, neg_neg]

private lemma laurentF_ne_zero : laurentF ≠ 0 := by
  intro h
  have hc := congrArg (fun x : Laurent2D => x.coeff (0, 0)) h
  unfold laurentF at hc
  simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single] at hc

private lemma laurentFStar_ne_zero : laurentFStar ≠ 0 := by
  intro h
  have h1 := congrArg laurentStar h
  rw [laurentFStar, laurentStar_invol, map_zero] at h1
  exact laurentF_ne_zero h1

private lemma laurent_lift_nonneg (x : Laurent2D)
    (hx : ∀ R ∈ x.coeff.support, 0 ≤ R.1 ∧ 0 ≤ R.2) :
    ∃ p : Poly2, poly2ToLaurent p = x := by
  let p : Poly2 :=
    ∑ R ∈ x.coeff.support,
      Polynomial.monomial R.2.toNat (Polynomial.monomial R.1.toNat (x.coeff R))
  refine ⟨p, ?_⟩
  dsimp only [p]
  rw [map_sum]
  have hterm : ∀ R ∈ x.coeff.support,
      poly2ToLaurent (Polynomial.monomial R.2.toNat (Polynomial.monomial R.1.toNat (x.coeff R)))
        = AddMonoidAlgebra.single R (x.coeff R) := by
    intro R hR
    obtain ⟨h1, h2⟩ := hx R hR
    unfold poly2ToLaurent
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [AddMonoidAlgebra.singleZeroRingHom_apply, single_pow_x, single_pow_y]
    change AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (x.coeff R)
      * AddMonoidAlgebra.single ((R.1.toNat : ℤ), (0 : ℤ)) 1
      * AddMonoidAlgebra.single ((0 : ℤ), (R.2.toNat : ℤ)) 1
      = AddMonoidAlgebra.single R (x.coeff R)
    rw [single_add_mul, single_add_mul, mul_one, mul_one]
    have hpair : ((R.1.toNat : ℤ), (R.2.toNat : ℤ)) = R :=
      Prod.ext (Int.toNat_of_nonneg h1) (Int.toNat_of_nonneg h2)
    have hsum_pair : ((0 : ℤ), (0 : ℤ)) + ((R.1.toNat : ℤ), (0 : ℤ)) + ((0 : ℤ), (R.2.toNat : ℤ)) = R := by
      calc ((0 : ℤ), (0 : ℤ)) + ((R.1.toNat : ℤ), (0 : ℤ)) + ((0 : ℤ), (R.2.toNat : ℤ))
          = ((R.1.toNat : ℤ), (R.2.toNat : ℤ)) := by ext <;> simp
        _ = R := hpair
    rw [hsum_pair]
  rw [Finset.sum_congr rfl hterm]
  exact AddMonoidAlgebra.sum_coeff_single x

private lemma exists_shift_nonneg (x : Laurent2D) :
    ∃ N : ℕ, ∀ R ∈ (AddMonoidAlgebra.single ((N : ℤ), (N : ℤ)) (1 : ℝ) * x).coeff.support,
      0 ≤ R.1 ∧ 0 ≤ R.2 := by
  let S := x.coeff.support
  let N : ℕ := S.sup fun R => max (-R.1).toNat (-R.2).toNat
  refine ⟨N, fun R hR => ?_⟩
  have hcoeff_ne : (AddMonoidAlgebra.single ((N : ℤ), (N : ℤ)) (1 : ℝ) * x).coeff R ≠ 0 :=
    Finsupp.mem_support_iff.mp hR
  have hcoeff_eq : (AddMonoidAlgebra.single ((N : ℤ), (N : ℤ)) (1 : ℝ) * x).coeff R
      = x.coeff (R - ((N : ℤ), (N : ℤ))) := by
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := R - ((N : ℤ), (N : ℤ)))]
    · simp
    · intro m' _
      constructor
      · intro hm; ext <;> have := congrArg Prod.fst hm <;> have := congrArg Prod.snd hm <;> dsimp at * <;> omega
      · intro hm; subst hm; ext <;> simp
  rw [hcoeff_eq] at hcoeff_ne
  have hR'_mem : R - ((N : ℤ), (N : ℤ)) ∈ S := Finsupp.mem_support_iff.mpr hcoeff_ne
  have hle : max (-(R - ((N : ℤ), (N : ℤ))).1).toNat (-(R - ((N : ℤ), (N : ℤ))).2).toNat ≤ N :=
    Finset.le_sup (f := fun R => max (-R.1).toNat (-R.2).toNat) hR'_mem
  have h1 : (-(R.1 - (N : ℤ))).toNat ≤ N := le_trans (le_max_left _ _) hle
  have h2 : (-(R.2 - (N : ℤ))).toNat ≤ N := le_trans (le_max_right _ _) hle
  constructor <;> omega

private lemma laurent_div_of_mul_FStar (g h : Laurent2D)
    (heq : g * laurentFStar = laurentF * h) :
    ∃ φ : Laurent2D, g = φ * laurentF := by
  obtain ⟨N1, hN1⟩ := exists_shift_nonneg g
  obtain ⟨N2, hN2⟩ := exists_shift_nonneg h
  let N : ℕ := max N1 N2
  have hlift_g : ∀ R ∈ (AddMonoidAlgebra.single ((N + 1 : ℤ), (N + 1 : ℤ)) (1 : ℝ) * g).coeff.support,
      0 ≤ R.1 ∧ 0 ≤ R.2 := by
    intro R hR
    have hsplit : AddMonoidAlgebra.single ((N + 1 : ℤ), (N + 1 : ℤ)) (1 : ℝ) * g
        = AddMonoidAlgebra.single ((N + 1 - N1 : ℤ), (N + 1 - N1 : ℤ)) (1 : ℝ)
          * (AddMonoidAlgebra.single ((N1 : ℤ), (N1 : ℤ)) (1 : ℝ) * g) := by
      rw [← mul_assoc, single_add_mul, mul_one]
      congr 1
      ext; simp
    rw [hsplit] at hR
    have hcoeff_ne : (AddMonoidAlgebra.single ((N + 1 - N1 : ℤ), (N + 1 - N1 : ℤ)) (1 : ℝ)
        * (AddMonoidAlgebra.single ((N1 : ℤ), (N1 : ℤ)) (1 : ℝ) * g)).coeff R ≠ 0 :=
      Finsupp.mem_support_iff.mp hR
    have hcoeff_eq : (AddMonoidAlgebra.single ((N + 1 - N1 : ℤ), (N + 1 - N1 : ℤ)) (1 : ℝ)
        * (AddMonoidAlgebra.single ((N1 : ℤ), (N1 : ℤ)) (1 : ℝ) * g)).coeff R
        = (AddMonoidAlgebra.single ((N1 : ℤ), (N1 : ℤ)) (1 : ℝ) * g).coeff
            (R - ((N + 1 - N1 : ℤ), (N + 1 - N1 : ℤ))) := by
      rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff
          (m₂ := R - ((N + 1 - N1 : ℤ), (N + 1 - N1 : ℤ)))]
      · simp
      · intro m' _
        constructor
        · intro hm; ext <;> have := congrArg Prod.fst hm <;> have := congrArg Prod.snd hm <;> dsimp at * <;> omega
        · intro hm; subst hm; ext <;> simp
    rw [hcoeff_eq] at hcoeff_ne
    have hmem' := hN1 _ (Finsupp.mem_support_iff.mpr hcoeff_ne)
    have hNge : N1 ≤ N := le_max_left _ _
    constructor <;> dsimp at hmem' <;> omega
  have hlift_h : ∀ R ∈ (AddMonoidAlgebra.single ((N : ℤ), (N : ℤ)) (1 : ℝ) * h).coeff.support,
      0 ≤ R.1 ∧ 0 ≤ R.2 := by
    intro R hR
    have hsplit : AddMonoidAlgebra.single ((N : ℤ), (N : ℤ)) (1 : ℝ) * h
        = AddMonoidAlgebra.single ((N - N2 : ℤ), (N - N2 : ℤ)) (1 : ℝ)
          * (AddMonoidAlgebra.single ((N2 : ℤ), (N2 : ℤ)) (1 : ℝ) * h) := by
      rw [← mul_assoc, single_add_mul, mul_one]
      congr 1
      ext; simp
    rw [hsplit] at hR
    have hcoeff_ne : (AddMonoidAlgebra.single ((N - N2 : ℤ), (N - N2 : ℤ)) (1 : ℝ)
        * (AddMonoidAlgebra.single ((N2 : ℤ), (N2 : ℤ)) (1 : ℝ) * h)).coeff R ≠ 0 :=
      Finsupp.mem_support_iff.mp hR
    have hcoeff_eq : (AddMonoidAlgebra.single ((N - N2 : ℤ), (N - N2 : ℤ)) (1 : ℝ)
        * (AddMonoidAlgebra.single ((N2 : ℤ), (N2 : ℤ)) (1 : ℝ) * h)).coeff R
        = (AddMonoidAlgebra.single ((N2 : ℤ), (N2 : ℤ)) (1 : ℝ) * h).coeff
            (R - ((N - N2 : ℤ), (N - N2 : ℤ))) := by
      rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff
          (m₂ := R - ((N - N2 : ℤ), (N - N2 : ℤ)))]
      · simp
      · intro m' _
        constructor
        · intro hm; ext <;> have := congrArg Prod.fst hm <;> have := congrArg Prod.snd hm <;> dsimp at * <;> omega
        · intro hm; subst hm; ext <;> simp
    rw [hcoeff_eq] at hcoeff_ne
    have hmem' := hN2 _ (Finsupp.mem_support_iff.mpr hcoeff_ne)
    have hNge : N2 ≤ N := le_max_right _ _
    constructor <;> dsimp at hmem' <;> omega
  obtain ⟨G, hG⟩ := laurent_lift_nonneg _ hlift_g
  obtain ⟨H, hH⟩ := laurent_lift_nonneg _ hlift_h
  let X1 : Polynomial ℝ := Polynomial.X
  let P : Poly2 := Polynomial.C (X1 + 1) * Polynomial.X + Polynomial.C X1
  let Q : Poly2 := Polynomial.X - Polynomial.C (-1 - X1)
  have hCX : poly2ToLaurent (Polynomial.C X1) = AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℝ) := by
    unfold poly2ToLaurent X1
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hY : poly2ToLaurent (Polynomial.X : Poly2) = AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : ℝ) := by
    unfold poly2ToLaurent
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hP_map : poly2ToLaurent P = AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : ℝ) * laurentF := by
    unfold P laurentF
    simp only [map_add, map_mul, map_one, hCX, hY, mul_add, add_mul, one_mul,
      single_add_mul, mul_one]
    have h11 : ((1 : ℤ), (1 : ℤ)) + (0, 0) = (1, 1) := by ext <;> simp
    have h01 : ((1 : ℤ), (1 : ℤ)) + (-1, 0) = (0, 1) := by ext <;> simp
    have h10 : ((1 : ℤ), (1 : ℤ)) + (0, -1) = (1, 0) := by ext <;> simp
    have h10_01 : ((1 : ℤ), (0 : ℤ)) + (0, 1) = (1, 1) := by ext <;> simp
    rw [h11, h01, h10, h10_01]
  have hQ_map : poly2ToLaurent Q = laurentFStar := by
    unfold Q laurentFStar laurentF
    simp only [map_sub, map_neg, map_one, map_add, hY, hCX,
      laurentStar_single]
    rw [← single_zero_one]
    have h1 : -((-1 : ℤ), (0 : ℤ)) = (1, 0) := by ext <;> simp
    have h2 : -((0 : ℤ), (-1 : ℤ)) = (0, 1) := by ext <;> simp
    have h3 : -((0 : ℤ), (0 : ℤ)) = (0, 0) := by ext <;> simp
    rw [h1, h2, h3]
    ring
  have hGQ_eq_PH : G * Q = P * H := by
    apply poly2ToLaurent_injective
    rw [map_mul, map_mul, hG, hQ_map, hP_map, hH]
    calc AddMonoidAlgebra.single ((N + 1 : ℤ), (N + 1 : ℤ)) 1 * g * laurentFStar
        = AddMonoidAlgebra.single ((N + 1 : ℤ), (N + 1 : ℤ)) 1 * (g * laurentFStar) := by ring
      _ = AddMonoidAlgebra.single ((N + 1 : ℤ), (N + 1 : ℤ)) 1 * (laurentF * h) := by rw [heq]
      _ = (AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) 1
            * AddMonoidAlgebra.single ((N : ℤ), (N : ℤ)) 1) * (laurentF * h) := by
          rw [single_add_mul, mul_one]
          congr 2
          ext <;> simp <;> ring
      _ = AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) 1 * laurentF
            * (AddMonoidAlgebra.single ((N : ℤ), (N : ℤ)) 1 * h) := by ring
  have heval_zero : Polynomial.eval (-1 - X1) (P * H) = 0 := by
    rw [← hGQ_eq_PH, Polynomial.eval_mul]
    have hQ_root : Polynomial.eval (-1 - X1) Q = 0 := by simp [Q]
    rw [hQ_root, mul_zero]
  rw [Polynomial.eval_mul] at heval_zero
  have hP_eval_ne : Polynomial.eval (-1 - X1) P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℝ => f.coeff 0) h0
    have hP_val : Polynomial.eval (-1 - X1) P = -X1 ^ 2 - X1 - 1 := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hP_val] at hc
    simp [X1] at hc
  have hH_root : Polynomial.eval (-1 - X1) H = 0 :=
    (mul_eq_zero.mp heval_zero).resolve_left hP_eval_ne
  have hQ_dvd_H : Q ∣ H := Polynomial.dvd_iff_isRoot.mpr hH_root
  obtain ⟨Φ, hΦ⟩ := hQ_dvd_H
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h1 := congrArg poly2ToLaurent h0
    rw [hQ_map, map_zero] at h1
    exact laurentFStar_ne_zero h1
  have hG_eq : G = P * Φ := by
    have hmul : G * Q = (P * Φ) * Q := by
      calc G * Q = P * H := hGQ_eq_PH
        _ = P * (Q * Φ) := by rw [hΦ]
        _ = (P * Φ) * Q := by ring
    exact mul_right_cancel₀ hQ_ne hmul
  let φ : Laurent2D := AddMonoidAlgebra.single (-(N : ℤ), -(N : ℤ)) (1 : ℝ) * poly2ToLaurent Φ
  refine ⟨φ, ?_⟩
  have hmap := congrArg poly2ToLaurent hG_eq
  rw [hG, map_mul, hP_map] at hmap
  have hcancel := congrArg (fun x => AddMonoidAlgebra.single (-(N + 1 : ℤ), -(N + 1 : ℤ)) (1 : ℝ) * x) hmap
  have hlhs : AddMonoidAlgebra.single (-(N + 1 : ℤ), -(N + 1 : ℤ)) (1 : ℝ)
      * (AddMonoidAlgebra.single ((N + 1 : ℤ), (N + 1 : ℤ)) (1 : ℝ) * g) = g := by
    rw [← mul_assoc, single_add_mul, mul_one]
    have hzero : (-(N + 1 : ℤ), -(N + 1 : ℤ)) + ((N + 1 : ℤ), (N + 1 : ℤ)) = (0, 0) := by
      ext <;> simp
    rw [hzero, single_zero_one, one_mul]
  have hrhs : AddMonoidAlgebra.single (-(N + 1 : ℤ), -(N + 1 : ℤ)) (1 : ℝ)
      * (AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : ℝ) * laurentF * poly2ToLaurent Φ)
      = φ * laurentF := by
    dsimp only [φ]
    have hshift : AddMonoidAlgebra.single (-(N + 1 : ℤ), -(N + 1 : ℤ)) (1 : ℝ)
        * AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : ℝ)
        = AddMonoidAlgebra.single (-(N : ℤ), -(N : ℤ)) (1 : ℝ) := by
      rw [single_add_mul, mul_one]
      congr 1
      ext <;> simp
    calc AddMonoidAlgebra.single (-(N + 1 : ℤ), -(N + 1 : ℤ)) 1
          * (AddMonoidAlgebra.single (1, 1) 1 * laurentF * poly2ToLaurent Φ)
        = (AddMonoidAlgebra.single (-(N + 1 : ℤ), -(N + 1 : ℤ)) 1
            * AddMonoidAlgebra.single (1, 1) 1) * poly2ToLaurent Φ * laurentF := by ring
      _ = AddMonoidAlgebra.single (-(N : ℤ), -(N : ℤ)) 1 * poly2ToLaurent Φ * laurentF := by
          rw [hshift]
  rw [hlhs, hrhs] at hcancel
  exact hcancel

private lemma laurent_mul_cancel_left (a b c : Laurent2D) (ha : a ≠ 0)
    (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  obtain ⟨Na, hNa⟩ := exists_shift_nonneg a
  obtain ⟨Nd, hNd⟩ := exists_shift_nonneg (b - c)
  obtain ⟨pa, hpa⟩ := laurent_lift_nonneg _ hNa
  obtain ⟨pd, hpd⟩ := laurent_lift_nonneg _ hNd
  have hprod : pa * pd = 0 := by
    apply poly2ToLaurent_injective
    rw [map_mul, map_zero, hpa, hpd]
    calc AddMonoidAlgebra.single ((Na : ℤ), (Na : ℤ)) 1 * a
          * (AddMonoidAlgebra.single ((Nd : ℤ), (Nd : ℤ)) 1 * (b - c))
        = AddMonoidAlgebra.single ((Na : ℤ), (Na : ℤ)) 1
            * AddMonoidAlgebra.single ((Nd : ℤ), (Nd : ℤ)) 1 * (a * (b - c)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hpa_ne : pa ≠ 0 := by
    intro hp0
    rw [hp0, map_zero] at hpa
    have hmul := congrArg (fun x => AddMonoidAlgebra.single (-(Na : ℤ), -(Na : ℤ)) (1 : ℝ) * x) hpa
    rw [mul_zero, ← mul_assoc, single_add_mul, mul_one] at hmul
    have hz : (-(Na : ℤ), -(Na : ℤ)) + ((Na : ℤ), (Na : ℤ)) = (0, 0) := by ext <;> simp
    rw [hz, single_zero_one, one_mul] at hmul
    exact ha hmul.symm
  have hpd_zero : pd = 0 := (mul_eq_zero.mp hprod).resolve_left hpa_ne
  rw [hpd_zero, map_zero] at hpd
  have hmul := congrArg (fun x => AddMonoidAlgebra.single (-(Nd : ℤ), -(Nd : ℤ)) (1 : ℝ) * x) hpd
  rw [mul_zero, ← mul_assoc, single_add_mul, mul_one] at hmul
  have hz : (-(Nd : ℤ), -(Nd : ℤ)) + ((Nd : ℤ), (Nd : ℤ)) = (0, 0) := by ext <;> simp
  rw [hz, single_zero_one, one_mul] at hmul
  exact sub_eq_zero.mp hmul.symm

theorem prop_4_3_band_diagonal_weights_proof
    (W : Matrix (Fin 2) (Fin 2) Laurent2D)
    (h00 : laurentStar (W 0 0) = W 0 0)
    (h11 : laurentStar (W 1 1) = W 1 1)
    (h10 : W 1 0 = laurentStar (W 0 1)) :
    (W * laurentA = laurentA * W ↔
      ∃ φ₀ φ₁ : Laurent2D,
        laurentStar φ₀ = φ₀ ∧
        laurentStar φ₁ = φ₁ ∧
        W = φ₀ • (1 : Matrix (Fin 2) (Fin 2) Laurent2D) + φ₁ • laurentA) ∧
    (∀ φ : Laurent2D, laurentStar φ = φ →
      ∀ k1 k2 : ℝ, evalLaurent φ k1 k2 = (evalCosine φ k1 k2 : ℂ)) := by
  constructor
  · constructor
    · intro hcomm
      have h01_eq : W 0 0 * laurentF = laurentF * W 1 1 := by
        have h := congrFun (congrFun hcomm 0) 1
        simpa [Matrix.mul_apply, laurentA, Fin.sum_univ_two] using h
      have hdiag : W 0 0 = W 1 1 := by
        apply laurent_mul_cancel_left laurentF (W 0 0) (W 1 1) laurentF_ne_zero
        rw [mul_comm, h01_eq]
      have h00_eq : W 0 1 * laurentFStar = laurentF * W 1 0 := by
        have h := congrFun (congrFun hcomm 0) 0
        simpa [Matrix.mul_apply, laurentA, Fin.sum_univ_two] using h
      obtain ⟨φ₁, hφ₁⟩ := laurent_div_of_mul_FStar (W 0 1) (W 1 0) h00_eq
      have hφ₁_star : laurentStar φ₁ = φ₁ := by
        have h10_val : W 1 0 = laurentStar φ₁ * laurentFStar := by
          rw [h10, hφ₁, map_mul, laurentFStar]
        rw [hφ₁, h10_val] at h00_eq
        have h1 : laurentF * (φ₁ * laurentFStar) = laurentF * (laurentStar φ₁ * laurentFStar) := by
          calc laurentF * (φ₁ * laurentFStar) = φ₁ * laurentF * laurentFStar := by ring
            _ = laurentF * (laurentStar φ₁ * laurentFStar) := h00_eq
        have h2 := laurent_mul_cancel_left laurentF _ _ laurentF_ne_zero h1
        have h3 : laurentFStar * φ₁ = laurentFStar * laurentStar φ₁ := by
          calc laurentFStar * φ₁ = φ₁ * laurentFStar := mul_comm _ _
            _ = laurentStar φ₁ * laurentFStar := h2
            _ = laurentFStar * laurentStar φ₁ := mul_comm _ _
        exact (laurent_mul_cancel_left laurentFStar _ _ laurentFStar_ne_zero h3).symm
      refine ⟨W 0 0, φ₁, h00, hφ₁_star, ?_⟩
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j
      · simp [laurentA]
      · simp [laurentA, hφ₁]
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          laurentA, Matrix.of_apply, Fin.isValue]
        change W 1 0 = W 0 0 * 0 + φ₁ * laurentFStar
        rw [mul_zero, zero_add, h10, hφ₁, map_mul, hφ₁_star, laurentFStar]
      · simp [laurentA, hdiag]
    · rintro ⟨φ₀, φ₁, _, _, rfl⟩
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, laurentA, Fin.sum_univ_two]; ring
  · intro φ hφ k1 k2
    have hcoeff_finset : ∀ (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → Laurent2D) (q : ℤ × ℤ),
        (∑ g ∈ s, f g).coeff q = ∑ g ∈ s, (f g).coeff q := by
      intro s f q
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    have hstar_coeff_all : ∀ (x : Laurent2D) (R : ℤ × ℤ), (laurentStar x).coeff (-R) = x.coeff R := by
      intro x R
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x, Finsupp.sum]
      conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single x, Finsupp.sum]
      rw [map_sum, hcoeff_finset, hcoeff_finset]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [laurentStar_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases h : g = R
      · subst h; simp
      · have hne : -g ≠ -R := fun h' => h (neg_inj.mp h')
        simp [h, hne]
    have hcoeff_neg : ∀ R : ℤ × ℤ, φ.coeff (-R) = φ.coeff R := by
      intro R
      have hc := congrArg (fun x : Laurent2D => x.coeff (-R)) hφ
      rw [hstar_coeff_all φ R] at hc
      exact hc.symm
    have hsupp_neg : ∀ R : ℤ × ℤ, R ∈ φ.coeff.support ↔ -R ∈ φ.coeff.support := fun R => by
      simp [Finsupp.mem_support_iff, hcoeff_neg]
    have hrev : evalLaurent φ k1 k2
        = ∑ R ∈ φ.coeff.support,
            (φ.coeff R : ℂ) * Complex.exp (-(Complex.I * (((R.1 : ℝ) * k1 + (R.2 : ℝ) * k2 : ℝ) : ℂ))) := by
      unfold evalLaurent
      refine Finset.sum_bij (fun R _ => -R) ?_ ?_ ?_ ?_
      · intro R hR; exact (hsupp_neg R).mp hR
      · intro a _ b _ hab; exact neg_inj.mp hab
      · intro R hR; exact ⟨-R, (hsupp_neg (-R)).mpr (by simpa using hR), neg_neg R⟩
      · intro R _
        rw [hcoeff_neg]
        congr 2
        have h1 : ((-R).1 : ℝ) = -(R.1 : ℝ) := by simp
        have h2 : ((-R).2 : ℝ) = -(R.2 : ℝ) := by simp
        push_cast [h1, h2]
        ring
    have h2 : (2 : ℂ) * evalLaurent φ k1 k2 = (2 : ℂ) * (evalCosine φ k1 k2 : ℂ) := by
      calc (2 : ℂ) * evalLaurent φ k1 k2
          = evalLaurent φ k1 k2 + evalLaurent φ k1 k2 := by ring
        _ = (∑ R ∈ φ.coeff.support,
              (φ.coeff R : ℂ) * Complex.exp (Complex.I * (((R.1 : ℝ) * k1 + (R.2 : ℝ) * k2 : ℝ) : ℂ)))
            + (∑ R ∈ φ.coeff.support,
              (φ.coeff R : ℂ) * Complex.exp (-(Complex.I * (((R.1 : ℝ) * k1 + (R.2 : ℝ) * k2 : ℝ) : ℂ)))) := by
            conv_rhs => rw [← hrev]
            unfold evalLaurent
            congr 1
            refine Finset.sum_congr rfl fun R _ => by push_cast; rfl
        _ = ∑ R ∈ φ.coeff.support,
              (φ.coeff R : ℂ) *
                (Complex.exp (Complex.I * (((R.1 : ℝ) * k1 + (R.2 : ℝ) * k2 : ℝ) : ℂ))
                  + Complex.exp (-(Complex.I * (((R.1 : ℝ) * k1 + (R.2 : ℝ) * k2 : ℝ) : ℂ)))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun R _ => by ring
        _ = ∑ R ∈ φ.coeff.support,
              (2 : ℂ) * ((φ.coeff R : ℂ) * (Real.cos ((R.1 : ℝ) * k1 + (R.2 : ℝ) * k2) : ℂ)) := by
            refine Finset.sum_congr rfl fun R _ => ?_
            set θ : ℝ := (R.1 : ℝ) * k1 + (R.2 : ℝ) * k2
            have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))
                = (2 : ℂ) * (Real.cos θ : ℂ) := by
              rw [Complex.ofReal_cos, Complex.cos]
              have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
              have h2 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
              rw [h1, h2]
              ring
            rw [hcos]
            ring
        _ = (2 : ℂ) * (evalCosine φ k1 k2 : ℂ) := by
            unfold evalCosine
            rw [← Finset.mul_sum]
            push_cast
            rfl
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

end BandDiagonal

end HoneycombXY
